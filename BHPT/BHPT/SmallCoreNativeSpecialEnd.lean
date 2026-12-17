module
public import BHPT.SmallCoreNativeDonorBill
public import BHPT.SmallCoreRegularFringeComplete
public import BHPT.SmallCoreExceptionalOrdinaryClosure

@[expose] public section

/-! Complete the donor block ledger from a schedule only for the
special guests. The donor terminal lists are paid after all other
special demands by the actual crossing count at their common tail.
We never assume that a conceptual matching was counted as a guest. -/
namespace BHPT.SmallCore.Regular.Layout.NativeLowPhases
open SafePairs SafePairs.Native SafePairs.Native.NativeChoice HighPivotPlacement SlotJoin Assisted
variable {F : Family g} {n spare I T e : Nat} {U : RawLedger F n spare (n/(2*I)) T (gap e)}
variable {D : List (Fin U.count)} {G : Family (m+1)} {R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool}
  {Z : Layout G (sort_family U.regular) D n R δ β p qual}
  {lo : ∀ e,0≤Z.terminalBase e} {hi : ∀ e,Z.terminalBase e≤1}
  {C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice}
  {H : Graph (m+1+p)} {B : PhysicalOrdinaryInput U H}
  {cut giantThreshold ordinaryThreshold : Nat} {E : List (Edge (m+1+p))}
  {zone : List (Fin (m+1+p))}
  (A : Z.NativeLowPhases C B cut giantThreshold ordinaryThreshold E zone)

variable (r : RosterSource (sort_family U.regular) G)

/-- Precise paid part of the non-donor, non-ordinary guests. -/
noncomputable abbrev specialBase :=
  E++Z.giantSeedDebits A.giants.high giantSeedDefault U.giantTags++
    A.giants.settled.history.flatMap (fun t => t.2.paid)

theorem early_eq : A.giants.settled.ledger=Z.fringeInternalDebits++A.specialBase := by
  simp only [GiantForestState.ledger,giantPaid,giantFringeBase,specialBase,List.append_assoc]

theorem original_paid : E⊆A.giants.settled.ledger := by
  rw [A.early_eq]
  exact fun _ h => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ h))

theorem donor_already_inside (i : Fin Z.chosen.donors.length)
    (x y : Fin (width n R)) (ne : x≠y) :
    Edge.ofDistinct ((Z.donorLoc i).toFun x) ((Z.donorLoc i).toFun y)
      (fun h => ne ((Z.donorLoc i).injective h))∈A.paid := by
  apply List.mem_append_left
  rw [A.early_eq]
  exact List.mem_append_left _ (Z.donor_inside_edge i x y ne)

theorem closed_panel (npos : 0<n)
    (rem : ∀ f,f∈(debitForest (cliqueZone Z.exceptionAndPassive) E).edges ↔ f∈H.edges) :
    ∀ x∈Z.exceptionAndPassive,∀ y∈Z.exceptionAndPassive,x≠y→
      Orientation.name (x,y)∈A.paid.map Subtype.val :=
  Z.ordinary_closes_exceptional C B A.bank A.invariant (fun _ _ _ => rfl) npos A.original_paid rem

/-- A handoff only for special guests. In addition to the primary
fringe edges, new edges cross the cut into R from outside the high
palette. The final field is a per-tail cap, not a donor coloring. -/
structure SpecialReceipt (d : Nat) where
  q : binQuota n (sort_family U.regular) m D
  skips : Fin (m+1)→List (Fin (m+1+p))
  skipDonor : ∀ x,skips x⊆Z.donorLabels
  oldOnly : ∀ x∈excluded (sort_family U.regular) m D,∀ y∈Z.fringeLabels,
    Orientation.name (activeHost p x,y)∈A.paid.map Subtype.val→y∈skips x
  extra : List (Edge (m+1+p))
  directed : ∀ f∈extra,∃ x∈Z.fringeLabels, x∉Z.highLabels ∧ ∃ y∈Z.regLabels,
    f.val=Orientation.name (x,y)
  fresh : (A.paid++extra).Nodup
  originals : NamedRoster (sort_family U.regular) (Z.specialRoster r)
    ((A.specialBase++extra++Z.primaryFringeEdges q skips).map Subtype.val)
  cap : ∀ x∈Z.donorLabels,x∉Z.highLabels→DonorLoad n d (targetsInto extra Z.regLabels x).length

namespace SpecialReceipt
variable {A r} {d : Nat} (W : A.SpecialReceipt r d)

theorem cross_use {x y : Fin (m+1+p)} (xf : x∈Z.fringeLabels)
    (hit : Orientation.name (x,y)∈W.extra.map Subtype.val) :
    x∉Z.highLabels ∧ y∈Z.regLabels := by
  obtain ⟨f,fm,fe⟩ := List.mem_map.mp hit
  obtain ⟨u,_,off,v,vr,eq⟩ := W.directed _ fm
  rcases Leaf.sorted_name_inj (fe.symm.trans eq) with h|h
  · exact ⟨h.1.symm ▸ off,h.2.symm ▸ vr⟩
  · exact False.elim (fringe_not_reg xf (h.1.symm ▸ vr))

theorem cross_touch (f : Edge (m+1+p)) (fm : f∈W.extra) :
    f.low∈Z.fringeLabels ∨ f.high∈Z.fringeLabels := by
  obtain ⟨_,uf,_,_,_,eq⟩ := W.directed f fm
  have nm : Orientation.name (f.low,f.high)=f.val := by
    rw [Orientation.name,ite_eq_left (show f.low.val≤f.high.val from Nat.le_of_lt f.property)]
    rfl
  rcases Leaf.sorted_name_inj (nm.trans eq) with h|h
  · exact .inl (h.1.symm ▸ uf)
  · exact .inr (h.2.symm ▸ uf)

theorem old_with_cross : ∀ x∈excluded (sort_family U.regular) m D,∀ y∈Z.fringeLabels,
    Orientation.name (activeHost p x,y)∈(A.paid++W.extra).map Subtype.val→y∈W.skips x := by
  intro x xm y yf h
  rw [List.map_append,List.mem_append] at h
  have xf := Z.special_palettes.mem_iff.mp (List.mem_append_left _
    (show activeHost p x∈primaryLabels (sort_family U.regular) m p D from List.mem_map.mpr ⟨x,xm,rfl⟩))
  exact W.oldOnly x xm y yf (h.resolve_right (fun s => fringe_not_reg yf (W.cross_use xf s).2))

theorem primary_zone (f : Edge (m+1+p)) (fm : f∈Z.primaryFringeEdges W.q W.skips) :
    f.low∈Z.fringeLabels ∧ f.high∈Z.fringeLabels := by
  obtain ⟨x,xm,y,ym,eq⟩ := (Z.mem_primaryFringeEdges _ _ _).mp fm
  have yf := (Z.payment_heads_valid W.q xm (W.skipDonor x) ym).1
  have xf := Z.special_palettes.mem_iff.mp (List.mem_append_left _
    (show activeHost p x∈primaryLabels (sort_family U.regular) m p D from List.mem_map.mpr ⟨x,xm,rfl⟩))
  have nm : Orientation.name (f.low,f.high)=f.val := by
    rw [Orientation.name,ite_eq_left (show f.low.val≤f.high.val from Nat.le_of_lt f.property)]
    rfl
  rcases Leaf.sorted_name_inj (nm.trans eq) with h|h
  · exact ⟨h.1.symm ▸ xf,h.2.symm ▸ yf⟩
  · exact ⟨h.1.symm ▸ yf,h.2.symm ▸ xf⟩

theorem cross_cap (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (ez : zone⊆Z.exceptionalLabels) (pos : 1≤cut) (big : 10^9≤n)
    (reserve : spare=n/10000) (large : 1000000≤d)
    {x : Fin (m+1+p)} (xd : x∈Z.donorLabels) :
    DonorLoad n d (targetsInto (A.paid++W.extra) Z.regLabels x).length := by
  rw [target_into_append]
  have h := A.donor_paid_rate run ez xd (by omega) pos
  by_cases high : x∈Z.highLabels
  · have xf := (Hall.mem_without.mp (Z.donor_sub_outer xd)).1
    have nil : targetsInto W.extra Z.regLabels x=[] :=
      List.eq_nil_iff_forall_not_mem.mpr fun _ hit => (W.cross_use xf (target_iff.mp hit).1).1 high
    rw [nil,List.append_nil]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h.1) _)
      (prior_high_load big reserve large)
  · rw [h.2 high,List.nil_append]
    exact W.cap x xd high

theorem no_cross_in_fringe {L : List (Edge (m+1+p))}
    (support : ∀ f∈L,f.low∈Z.fringeLabels ∧ f.high∈Z.fringeLabels) (x : Fin (m+1+p)) :
    targetsInto L Z.regLabels x=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y hy
  obtain ⟨h,yr⟩ := target_iff.mp hy
  exact Z.no_base_regular_contact _ support yr ((Orientation.name_swap (x,y)).symm ▸ h)

set_option maxHeartbeats 1400000 in
include W in
theorem finish (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (ez : zone⊆Z.exceptionalLabels) (pos : 1≤cut) (big : 10^9≤n)
    (reserve : spare=n/10000) (large : 1000000≤d)
    (q : Scale n R δ) (a : Accepted G n R (kept (sort_family U.regular) m D))
    (thin : 40*BlockClass.theta R≤β) (cheap : 1000*β≤1)
    (host : m+1+p=2*n+1) (scale : Z.DonorScale d)
    (rem : ∀ f,f∈(debitForest (cliqueZone Z.exceptionAndPassive) E).edges ↔ f∈H.edges) :
    Nonempty (A.LateReceipt r) := by
  have exDone (x) (hx : x∈Z.exceptionAndPassive) (y) (hy : y∈Z.exceptionAndPassive)
      (ne : x≠y) : Orientation.name (x,y)∈(A.paid++W.extra).map Subtype.val := by
    rw [List.map_append]
    exact List.mem_append_left _ (A.closed_panel q.npos rem x hx y hy ne)
  obtain ⟨pan,rows,nd,done,sides⟩ := Z.complete_donor_fringe q a thin cheap W.q W.skips W.skipDonor
    (A.paid++W.extra) W.fresh W.old_with_cross exDone
    (fun i x y ne => List.mem_append_left _ (A.donor_already_inside i x y ne))
  let prim := Z.primaryFringeEdges W.q W.skips
  let inside := Z.donorPanelPay pan
  let before := A.paid++W.extra++prim++inside
  have rates (i : Fin Z.chosen.donors.length) (u : Fin (width n R)) :
      donorHeight n d+(targetsInto before Z.regLabels ((Z.donorLoc i).toFun u)).length≤Z.regLabels.length := by
    unfold before
    rw [target_into_append,target_into_append,no_cross_in_fringe (L:=inside) sides,
      no_cross_in_fringe (L:=prim) W.primary_zone,List.append_nil,List.append_nil]
    exact scale.room host (W.cross_cap run ez pos big reserve large (Z.donor_loc_iff.mpr ⟨i,u,rfl⟩))
  obtain ⟨L,T,key,unique,cross⟩ := Z.donor_batch_settle (E:=before) nd pan (fun i => (rows i).1)
    (fun i => (rows i).2) (Z.block_labels_nd (List.nodup_finRange _))
    (fun _ h f => fringe_not_reg f h) (fun _ => donorHeight n d) (scale.fits q) rates
  let out := (List.finRange Z.chosen.donors.length).flatMap (fun i => (L i).spent)
  refine ⟨⟨W.extra++prim++inside++out,?_,?_,?_,?_⟩⟩
  · intro f fm
    rcases List.mem_append.mp fm with other|out
    · rcases List.mem_append.mp other with earlier|p
      · rcases List.mem_append.mp earlier with sp|pr
        · exact W.cross_touch _ sp
        · exact .inl (W.primary_zone f pr).1
      · exact .inl (sides f p).1
    · exact cross f out
  · simp only [←List.append_assoc]
    exact unique
  · intro x hx y hy ne
    have complete : Orientation.name (x,y)∈(before++out).map Subtype.val := by
      rw [List.map_append]
      exact List.mem_append_left _ (done x hx y hy ne)
    simp only [←List.append_assoc]
    exact complete
  · have full := (Z.donor_bill r pan (fun i => (rows i).1) L T key).append W.originals
      (Z.special_donor_unique r)
    refine full.permute (Z.special_donor_split r) ?_
    rw [A.early_eq,←List.map_append]
    apply List.Perm.map
    change (Z.fringeInternalDebits++inside++out++(A.specialBase++W.extra++prim)).Perm _
    simpa only [List.append_assoc] using
      ((List.perm_append_comm (l₁:=inside++out) (l₂:=A.specialBase++W.extra++prim)).append_left
        Z.fringeInternalDebits)

end SpecialReceipt

end BHPT.SmallCore.Regular.Layout.NativeLowPhases
