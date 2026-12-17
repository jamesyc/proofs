module
public import BHPT.SmallCoreSelectedNativeCounts

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted ExceptionalSpread MultiLeaf DiffuseOwner
variable {m w : Nat} {F : Family m} {H : Graph w}
    {Q : Frames F H} {label : Fin m→Fin w} (S : SelectedSites Q label)

/-- The fan at one chosen native site, whether its original leaves are all
still pending or some were spent earlier. -/
theorem SelectedSites.fan_exact (i : Fin m) (u : Fin (F i).order) (us : u∈S.sites i) :
    ((Q i).pending.filter (fun x=>decide ((Q i).parent x=u))).Perm (freeTips (F i) (Q i).live u) := by
  apply (List.perm_ext_iff_of_nodup ((Q i).pendingND.filter _)
    ((withheld_distinct (F i).graph u).filter _)).mpr
  intro x
  have same := S.row_exact i (u,x)
  have row : (u,x)∈auxRows (live:=fun i=>(Q i).live) S.sites i ↔
      x∈freeTips (F i) (Q i).live u := by
    constructor
    · intro h
      exact List.mem_filter.mpr ⟨(ticket_spec h).2.1,decide_eq_true (ticket_spec h).2.2⟩
    · intro h
      apply List.mem_flatMap.mpr
      refine ⟨u,us,?_⟩
      have size : (freeTips (F i) (Q i).live u).length≤tipCount (F i) u :=
        List.length_filter_le _ _
      unfold siteTickets
      rw [List.take_of_length_le size]
      exact List.mem_map.mpr ⟨x,h,rfl⟩
  change _↔x∈freeTips (F i) (Q i).live u
  rw [←row,same,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun ⟨h,eq⟩=>⟨h,eq.symm,us⟩,fun ⟨h,eq,_⟩=>⟨h,eq.symm⟩⟩

/-- If earlier stages did not pay any tips at these exact physical sites,
pending fan sizes are the full original fan sizes. -/
theorem SelectedSites.fan_full (i : Fin m) (u : Fin (F i).order) (us : u∈S.sites i)
    (unspent : ∀ x,x∈withheldLeaves (F i).graph u→x∉(Q i).live) :
    ((Q i).pending.filter (fun x=>decide ((Q i).parent x=u))).length=tipCount (F i) u := by
  have clean : freeTips (F i) (Q i).live u=withheldLeaves (F i).graph u := by
    apply List.filter_eq_self.mpr
    intro v h
    exact decide_eq_true (unspent v h)
  exact (S.fan_exact i u us).length_eq.trans (congrArg List.length clean)

private theorem filtered_sum_by_key {α β : Type} [DecidableEq β] (L : List α) (p : α→β)
    (K : List β) (nd : K.Nodup) (take : β→Bool) :
    (L.filter fun x=>decide (p x∈K) && take (p x)).length =
      (K.map fun k=>if take k then (L.filter fun x=>decide (p x=k)).length else 0).sum := by
  induction K with
  | nil => simp
  | cons k R ih =>
    have d := List.nodup_cons.mp nd
    change _=(if take k then (L.filter fun x=>decide (p x=k)).length else 0)+
      (R.map fun k=>if take k then (L.filter fun x=>decide (p x=k)).length else 0).sum
    rw [←ih d.2]
    by_cases h : take k
    · rw [ite_eq_left h]
      let D := L.filter (fun x=>decide (p x∈k::R) && take (p x))
      let f := fun x=>decide (p x=k)
      have eq₁ : D.filter f=L.filter f := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro x _
        by_cases z : p x=k <;> simp [f,z,h]
      have eq₂ : D.filter (fun x=> !f x)=L.filter (fun x=>decide (p x∈R) && take (p x)) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro x _
        by_cases z : p x=k <;> simp [f,z,d.1]
      exact (Graph.length_filter_split D f).symm.trans (by rw [eq₁,eq₂])
    · rw [ite_eq_right h,Nat.zero_add]
      apply congrArg List.length
      apply List.filter_congr
      intro x _
      by_cases z : p x=k <;> simp [z,d.1,h]

/-- Exact decomposition into original sites using the original parent function.
The list of sites is never reconstructed from a numerical pile. -/
theorem SelectedSites.pending_count_by_sites (i : Fin m) (take : Fin m→Bool) :
    S.pendingCount i take=((S.sites i).attach.map (fun u=>if take (S.address i u) then
      ((Q i).pending.filter (fun x=>decide ((Q i).parent x=u.val))).length else 0)).sum := by
  let gate (u : Fin (F i).order) := if h : u∈S.sites i then take (S.address i ⟨u,h⟩) else false
  have parts := filtered_sum_by_key (Q i).pending (Q i).parent (S.sites i) (S.distinct i) gate
  unfold SelectedSites.pendingCount
  have left : ((Q i).pending.filter (fun x=>if h : (Q i).parent x∈S.sites i then
      take (S.address i ⟨(Q i).parent x,h⟩) else false)).length=
    ((Q i).pending.filter (fun x=>decide ((Q i).parent x∈S.sites i) && gate ((Q i).parent x))).length := by
    apply congrArg List.length
    exact List.filter_congr (by intro x _; by_cases h : (Q i).parent x∈S.sites i <;> simp [gate,h])
  refine left.trans (parts.trans ?_)
  let bill (k : Fin (F i).order) := if gate k then
    ((Q i).pending.filter (fun x=>decide ((Q i).parent x=k))).length else 0
  change ((S.sites i).map bill).sum=_
  refine (congrArg (fun L : List (Fin (F i).order)=>(L.map bill).sum) (List.attach_map_subtype_val (S.sites i)).symm).trans ?_
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  simp [bill,gate,u.property]

def SelectedSites.originalWeight (x i : Fin m) : Nat :=
  ((S.sites i).attach.map (fun u => if S.address i u=x then tipCount (F i) u.val else 0)).sum

theorem SelectedSites.weight_full
    (unspent : ∀ i u,u∈S.sites i→∀ x,x∈withheldLeaves (F i).graph u→x∉(Q i).live)
    (x i : Fin m) : S.weight x i=S.originalWeight x i := by
  unfold SelectedSites.weight SelectedSites.originalWeight
  rw [S.pending_count_by_sites]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  simp only [decide_eq_true_eq,S.fan_full i u.val u.property (unspent i u.val u.property)]

end BHPT.SmallCore.ExceptionalSelected
