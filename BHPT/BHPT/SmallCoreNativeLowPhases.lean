module
public import BHPT.SmallCoreNativeOrdinaryFront

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native SafePairs.Native.NativeChoice HighPivotPlacement SlotJoin
variable {F : Family g} {n spare I T e : Nat} {U : RawLedger F n spare (n/(2*I)) T (gap e)}
variable {D : List (Fin U.count)} {G : Family (m+1)} {R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool}
  {Z : Layout G (sort_family U.regular) D n R δ β p qual}
  {lo : ∀ e,0≤Z.terminalBase e} {hi : ∀ e,Z.terminalBase e≤1}
  (C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice)
  {H : Graph (m+1+p)} (B : PhysicalOrdinaryInput U H)
  (cut giantThreshold ordinaryThreshold : Nat) (E : List (Edge (m+1+p)))
  (zone : List (Fin (m+1+p)))

/-- Both native low-forest phases over one actual affine choice, with
fresh private anchors selected before any giant insertion. -/
structure NativeLowPhases where
  reserved : List (Fin (m+1+p))
  reserveSize : reserved.length=U.ordinaryCount
  giants : Z.NativeGiantRound U C cut giantThreshold E reserved
  bank : Z.OrdinaryBank C B giants.settled.ledger zone cut
  ordinary : WholeState (Z:=Z) (C:=C) (B:=B) (earlier:=giants.settled.ledger) (zone:=zone)
    (fun _ _ => true) U.ordinaryCount
  invariant : WholeInvariant (fun _ _ => true) bank ordinaryThreshold U.ordinaryCount ordinary

  address : ∀ i v,(h : v∈(bank.plan i).high) →
    (bank.seed i).map.image v=giants.high.donor.image (U.ordinaryHighSite cut i v ((bank.plan i).validHigh v h))

set_option maxHeartbeats 1600000 in
theorem native_low_phases
    (input : SortedInput (sort_family U.regular) n m) (regDefault : Fin U.count)
    (registered : U.giantNames⊆D)
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (available : H.edges⊆(debitForest Z.hostGraph (Z.internalDebits++E)).edges)
    (rowEnds : ∀ d∈H.edges,d.low∈zone ∧ d.high∈zone)
    (zoneE : zone⊆Z.exceptionalLabels) (n0 : 0<n)
    (anchorStock : 2*passive (totalEdges U.ordinary) n+1≤Z.regLabels.length)
    (I0 : 0<I) (eRoom : ordinaryGeometryDen (64*I)≤e)
    (nRoom : ordinaryGeometryDen (64*I)≤n) (big : 10^37*(64*I)≤n)
    (eSlot : 2*slotDen I≤e) (nSlot : 2*slotDen I≤n)
    (ordinaryPos : 0<ordinaryThreshold)
    (ss : spare≤n) (cutPositive : 1≤cut)
    (many : 100000≤Z.l) (host : m+1+p=2*n+1) (thin : 100*Z.fringeLabels.length≤n)
    (highBudget : 2*totalEdges U.unrestricted≤(cut+1)*min Z.highDonor₀.length Z.highDonor₁.length)
    (busy : Nat)
    (massBudget : 2*mass (Regular.marked U.marked) (Regular.sizes U.regular)<giantThreshold*(busy+1))
    (space : 2*spare+U.ordinaryCount+4*(2*spare)+busy+(giantThreshold+cut)≤n)
    (net : U.ordinaryCount+Z.highLabels.length+(2*totalEdges U.ordinary)/ordinaryThreshold+
      (ordinaryThreshold+cut)+(giantThreshold+cut)+n/10000≤n/50) :
    Nonempty (Z.NativeLowPhases C B cut giantThreshold ordinaryThreshold E zone) := by
  obtain ⟨lane,laneR,laneInj⟩ := U.private_anchor_addresses n0 Z.regLabels
    (Z.block_labels_nd (List.nodup_finRange _)) anchorStock
  let reserved := List.ofFn lane
  have len : reserved.length=U.ordinaryCount := List.length_ofFn
  have laneList (i : Fin U.ordinaryCount) : lane i∈reserved := List.mem_ofFn.mpr ⟨i,rfl⟩
  have sp : 2*spare+reserved.length+4*(2*spare)+busy+(giantThreshold+cut)≤n := len ▸ space
  obtain ⟨A⟩ := new_forests_of_early_run (C:=C) input regDefault registered run ss cutPositive
    many host thin highBudget busy massBudget sp
  have room (j : Fin U.ordinaryCount) : 2*(U.row B.rows.rows j).length<(U.ordinary j).order :=
    U.row_slot_outside I0 eSlot nSlot j _ (U.row_fit B.rows.rows B.rows.fit j)
  have netExact : reserved.length+Z.highLabels.length+(2*totalEdges U.ordinary)/ordinaryThreshold+
      (ordinaryThreshold+cut)+(giantThreshold+cut)+n/10000≤n/50 := by simpa only [len] using net
  obtain ⟨K,S,inv,addr⟩ := A.run_ordinary B run lane laneR laneInj laneList zone zoneE
    available rowEnds (fun _ _ => true) I0 eRoom nRoom big ordinaryThreshold ordinaryPos
    many host thin netExact room
  exact ⟨⟨reserved,len,A,K,S,inv,addr⟩⟩

namespace NativeLowPhases
variable {C B cut giantThreshold ordinaryThreshold E zone}
  (A : Z.NativeLowPhases C B cut giantThreshold ordinaryThreshold E zone)

noncomputable abbrev paid := A.giants.settled.ledger++A.ordinary.debit.spent.edges

theorem prior_from_actual_low_phases (later : List (Edge (m+1+p)))
    (laterNoCross : ∀ e∈later,∀ i j x y,
      (Z.regLoc i).toFun x=e.low→(Z.regLoc j).toFun y=e.high→i=j)
    (noRepeat : (Z.physicalPriorNames (A.paid++later)).Nodup)
    (total : (A.paid++later).length+
      Series (fun i => totalEdges (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len))=
        (Edge.complete (m+1+p)).length)
    (fringe : ∀ x∈Z.fringeLabels,∀ y∈Z.fringeLabels,x≠y→
      Orientation.name (x,y)∈(A.paid++later).map Subtype.val) :
    Z.OriginalPrior C (A.paid++later) ((giantThreshold+cut)+(ordinaryThreshold+cut)) :=
  Z.replay_prior_from_installed C A.giants.settled.unique A.bank (fun _ _ => true)
    A.ordinary A.invariant later (giantThreshold+cut) A.giants.settled.safe
    laterNoCross noRepeat total fringe A.giants.settled.safe_cap

end NativeLowPhases
end BHPT.SmallCore.Regular.Layout
