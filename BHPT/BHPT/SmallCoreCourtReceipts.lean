module
public import BHPT.SmallCoreCourtSides

@[expose] public section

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

open MultiLeaf

variable (r : RosterSource (sort_family U.regular) G) (d : Nat)

/-- Sufficient data before any late special leaf has been placed.
The roster, hosts and load counts must come from the actual embeddings. -/
structure CourtInput where
  q : binQuota n (sort_family U.regular) m D
  V : Z.Court spare
  k : Nat
  names : (V.groups.flatMap LeafGroup.ids).Perm (Z.specialRoster r)
  old : (A.specialBase.map Subtype.val).Perm ((V.groups.flatMap LeafGroup.old).map Subtype.val)
  protect : ∀ b∈V.groups,∀ x∈b.tails,x∉Z.highLabels
  out : V.OutletRates A.paid
  sides : V.SideRates A.paid k
  cap : ∀ x∈Z.donorLabels,x∉Z.highLabels→DonorLoad n d (pendingAt V.frames [] x).length

variable {A d r} (J : A.CourtInput r d)

namespace CourtInput

theorem names_exact (W : J.V.Progress J.q A.paid) (all : ∀ e,e∈W.rows.map Prod.fst)
    (rate : 30*β≤1) :
    NamedRoster (sort_family U.regular) (Z.specialRoster r)
      ((A.specialBase++W.extra++Z.primaryFringeEdges J.q J.V.skips).map Subtype.val) := by
  have nd := J.names.nodup_iff.mpr (List.nodup_append.mp (Z.special_donor_unique r)).2.1
  have bill := LeafGroup.graft J.V.groups W.valid all nd
  apply bill.permute J.names
  rw [List.map_append,List.map_append,List.map_append,List.append_assoc (A.specialBase.map Subtype.val)]
  apply J.old.symm.append
  rw [W.balance]
  exact ((J.V.fringe_ledger J.q rate).append_right _).trans List.perm_append_comm

theorem directed (W : J.V.Progress J.q A.paid) :
    ∀ f∈W.extra,∃ x∈Z.fringeLabels, x∉Z.highLabels ∧ ∃ y∈Z.regLabels,
    f.val=Orientation.name (x,y) := by
  intro f fm
  have hit : f.val∈W.fresh.map (receiptName J.V.frames) := by
    rw [←W.balance];exact List.mem_map_of_mem fm
  obtain ⟨a,am,e⟩ := List.mem_map.mp hit
  have legal := J.protect _ (List.get_mem J.V.groups _) _ (LeafGroup.tail_list J.V.groups a.1)
  exact ⟨_,(W.forward _ am).2,legal,_,(W.forward _ am).1,e.symm⟩

theorem bounded (W : J.V.Progress J.q A.paid) (x : Fin (m+1+p))
    (xd : x∈Z.donorLabels) (xh : x∉Z.highLabels) :
    DonorLoad n d (targetsInto W.extra Z.regLabels x).length := by
  have reserved := W.demand_cap (Hall.mem_without.mp (Z.donor_sub_outer xd)).1
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ reserved) _) (J.cap _ xd xh)

include J in
theorem finish (ez : zone⊆Z.exceptionalLabels) (input : SortedInput (sort_family U.regular) n m)
    (host : m+1+p=2*n+1) (thin : 100*Z.fringeLabels.length≤n)
    (ss : 10*spare≤n) (rate : 30*β≤1) : Nonempty (A.SpecialReceipt r d) := by
  have opening := A.seat_opening J.V ez J.old
  obtain ⟨W,all⟩ := Court.Progress.finish_all J.V J.q opening input host thin ss rate J.out J.sides
  have fresh : (A.paid++W.extra).Nodup :=
    ((List.sublist_append_left A.paid (J.V.prepaid J.q)).append (.refl _)).nodup W.valid.hostND
  exact ⟨⟨J.q,J.V.skips,J.V.skips_donor,J.V.skip_old opening,W.extra,J.directed W,fresh,
    J.names_exact W all rate,J.bounded W⟩⟩

end CourtInput
end BHPT.SmallCore.Regular.Layout.NativeLowPhases
