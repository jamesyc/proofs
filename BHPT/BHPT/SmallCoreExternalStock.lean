module
public import BHPT.SmallCoreExternalDebit

@[expose] public section
namespace BHPT.SmallCore.Regular
open SafePairs BlockEligibility SampleFactorial.Tickets

private theorem inject_list {V L : List α} (sub : V⊆L) :
    ∃ K : List (Fin L.length),K.map L.get=V := by
  induction V with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨j,eq⟩ := List.get_of_mem (sub List.mem_cons_self)
    obtain ⟨K,km⟩ := ih (fun _ hm => sub (List.mem_cons_of_mem _ hm))
    exact ⟨j::K,by rw [List.map_cons,eq,km]⟩

private theorem count_layers {L : List (List α)} (f : α→Fin b) (x : Fin b)
    (once : ∀ T∈L,(bucket T f x).length=1) : (bucket L.flatten f x).length=L.length := by
  induction L with
  | nil => rfl
  | cons T L ih =>
    have h := once T List.mem_cons_self
    have i := ih (fun _ tm => once _ (List.mem_cons_of_mem _ tm))
    unfold bucket at h i ⊢
    rw [List.flatten_cons,List.filter_append,List.length_append,h,i,List.length_cons,Nat.add_comm]

/-- Transport disjoint perfect layers on raw IDs to an actual factor
of any residual graph containing them, without altering its copy list. -/
theorem reserve_from_rows (G : BipartiteCopies b b p) (M : List (Fin p))
    (L : List (List (Fin p))) (nd : L.flatten.Nodup) (inside : L.flatten⊆M)
    (each : ∀ T∈L,(∀ i,(bucket T G.left i).length=1) ∧
                   (∀ x,(bucket T G.right x).length=1)) :
    ∃ R : (G.restrict M).Reserve L.length,R.factor.copies.map M.get=L.flatten := by
  obtain ⟨K,eq⟩ := inject_list inside
  have fresh : K.Nodup := by
    rw [←eq] at nd
    exact (List.pairwise_map.mp nd).imp (fun h same => h (congrArg _ same))
  have l : ∀ i,(bucket K (G.restrict M).left i).length=L.length := by
    intro i
    change (bucket K (G.left ∘ M.get) i).length=_
    rw [← BipartiteCopies.mapped_bucket,eq]
    exact count_layers _ _ (fun T tm => (each T tm).1 i)
  have r : ∀ x,(bucket K (G.restrict M).right x).length=L.length := by
    intro x
    change (bucket K (G.right ∘ M.get) x).length=_
    rw [← BipartiteCopies.mapped_bucket,eq]
    exact count_layers _ _ (fun T tm => (each T tm).2 x)
  obtain ⟨layers⟩ := ((G.restrict M).restrict K).regular_layers L.length
    (fun i => (BipartiteCopies.restrict_left _ _ i).trans (l i))
    (fun i => (BipartiteCopies.restrict_right _ _ i).trans (r i))
  exact ⟨⟨⟨K,fresh,l,r⟩,layers⟩,eq⟩

namespace Panel
variable {F : Family b} {δ : Rat} {B : SettledBlock F δ} (A : Panel B v)

noncomputable def later := (Table.rows B).drop A.heads.length

theorem charged_early (e : A.Index) :
    A.idAt e∈((Table.rows B).take A.heads.length).flatten := by
  let j := (A.index e).1
  have len : A.heads.length≤(Table.rows B).length := by
    rw [Table.rows,original_layers_count]
    exact A.room
  have lt : j.val<((Table.rows B).take A.heads.length).length := by
    rw [List.length_take_of_le len]
    exact j.isLt
  apply List.mem_flatten_of_mem (List.getElem_mem lt)
  rw [List.getElem_take]
  exact (Table.placed B (Fin.castLE A.room j) (A.index e).2).1

theorem later_fresh : A.later.flatten⊆A.remainder := by
  have nd : (Table.rows B).flatten.Nodup := original_layers_disjoint _ B.factor
  rw [←List.take_append_drop A.heads.length (Table.rows B),List.flatten_append] at nd
  intro e em
  apply (residual_id_iff _).mpr
  intro used
  rcases List.mem_append.mp used with old|new
  · obtain ⟨L,lm,f⟩ := List.mem_flatten.mp em
    exact original_ids_fresh _ B.factor _
      ((original_layers_partition _ B.factor).mem_iff.mp
        (List.mem_flatten_of_mem (List.drop_subset _ _ lm) f)) old
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp new
    exact (List.nodup_append.mp nd).2.2 _ (A.charged_early i) _ em rfl

theorem later_length : A.later.length=reserveSize (exactMean F)-A.heads.length := by
  rw [later,List.length_drop,Table.rows,original_layers_count]

/-- The unused part of the same internal factor remains a real factor
of the new remainder with exactly these original leaves. -/
theorem actual_reserve (k : Nat) (fits : k≤reserveSize (exactMean F)-A.heads.length) :
    ∃ R : (residualGraph B.core.frames A.ledger).Reserve k,
      originalReserveIDs _ R=(A.later.take k).flatten := by
  have nd : (Table.rows B).flatten.Nodup := original_layers_disjoint _ B.factor
  rw [←List.take_append_drop A.heads.length (Table.rows B),List.flatten_append] at nd
  have tail : A.later.flatten.Nodup := (List.nodup_append.mp nd).2.1
  rw [←List.take_append_drop k A.later,List.flatten_append] at tail
  have sub : (A.later.take k).flatten⊆A.remainder := by
    intro e em
    apply A.later_fresh
    rw [←List.take_append_drop k A.later,List.flatten_append]
    exact List.mem_append_left _ em
  have H := reserve_from_rows (MultiLeaf.copies B.core.frames) A.remainder
    (A.later.take k) (List.nodup_append.mp tail).1 sub (fun T tm =>
      original_layers_once _ B.factor T (List.drop_subset _ _ (List.take_subset _ _ tm)))
  have len := List.length_take_of_le (show k≤A.later.length by rwa [A.later_length])
  rw [len] at H
  exact H

end Panel
end BHPT.SmallCore.Regular
