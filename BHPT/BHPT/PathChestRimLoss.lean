module
public import BHPT.PathChestRimReceipts

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Linear Vacancy Round
variable {b : Nat} {I O Z L : List (Fin b)} {E X Y : ArcStock b} {v : Data b}
  {A : ArcStock b} {u : Site b} {D : List (Trio b)} {ε g d : Rat} 

theorem link_subset (sub : X ⊆ E) {u w : Site b} (h : linked X u w) :
    linked E u w :=
  decide_eq_true <| (of_decide_eq_true h).imp (fun k => sub k) (fun k => sub k)

theorem neighbours_mono (sub : X ⊆ E) (c : Role) (L : List (Fin b)) (F : List (Site b)) :
    Round.neighbours X c L F ≤ Round.neighbours E c L F := by
  apply Rat.natCast_le_natCast.mpr
  apply List.countP_mono_left
  intro x _ hx
  exact List.all_eq_true.mpr (fun u hu => link_subset sub (List.all_eq_true.mp hx u hu))

theorem buried {B : List (Chip b)} (q : Draw E v.I v.O B)
    (s : Split v) (uO : u.2 ∈ v.O) {w : Site b} (wI : w.2 ∈ v.I)
    (paid : (u,w) ∈ spend B ∨ (w,u) ∈ spend B) :
    w.2 ∈ ban B true u ++ ban B false u := by
  rcases paid with h | h
  · obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
    have o := (edge_mem q ha).2
    rcases wedge_iff.mp h with k | k | k
    · exact False.elim (s.not_inner o.2 ((congrArg (fun d => d.2.2) k) ▸ wI))
    · have one : u = a.1.2 := congrArg Prod.fst k
      have two : w.2 = a.2 := congrArg (fun d => d.2.2) k
      rw [two]
      exact List.mem_append_right _ (ban_mem ha false one.symm)
    · exact False.elim (s.not_inner uO ((congrArg (fun d => d.1.2) k).symm ▸
        (q.allowed _ ha).1))
  · obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
    have o := (edge_mem q ha).2
    rcases wedge_iff.mp h with k | k | k
    · exact False.elim (s.not_inner o.1 ((congrArg (fun d => d.1.2) k) ▸ wI))
    · exact False.elim (s.not_inner uO ((congrArg (fun d => d.2.2) k).symm ▸
        (q.allowed _ ha).1))
    · have one : u = a.1.1 := congrArg Prod.snd k
      have two : w.2 = a.2 := congrArg (fun d => d.1.2) k
      rw [two]
      exact List.mem_append_left _ (ban_mem ha true one.symm)

/-- Deletion can only change a link by spending one of its two directions. -/
theorem debit {B : List (Chip b)} (q : Draw E v.I v.O B)
    (s : Split v) (uO : u.2 ∈ v.O) {w : Site b} (wI : w.2 ∈ v.I)
    (vis : linked E w u) :
    linked (rest E B) w u = true ∨ w.2 ∈ ban B true u ++ ban B false u := by
  rw [linked,decide_eq_true_eq] at vis ⊢
  rcases vis with a | a
  · by_cases h : (w,u) ∈ spend B
    · exact .inr (buried q s uO wI (.inr h))
    · exact .inl (.inl (rest_mem.mpr ⟨a,h⟩))
  · by_cases h : (u,w) ∈ spend B
    · exact .inr (buried q s uO wI (.inl h))
    · exact .inl (.inr (rest_mem.mpr ⟨a,h⟩))

theorem debit_count {B : List (Chip b)} (q : Draw E v.I v.O B) (s : Split v)
    (uO : u.2 ∈ v.O) (nd : L.Nodup) (sub : L ⊆ v.I) (c : Role) :
    Round.neighbours E c L [u] ≤ Round.neighbours (rest E B) c L [u] +
      mass (ban B true u ++ ban B false u) := by
  unfold Round.neighbours mass
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter,←Rat.natCast_add,
    ←List.length_append]
  apply Rat.natCast_le_natCast.mpr
  apply List.Nodup.length_le_of_subset (nd.filter _)
  intro x hx
  obtain ⟨hx,h⟩ := List.mem_filter.mp hx
  simp only [canSee,List.all_cons,List.all_nil,Bool.and_true] at h
  rcases debit q s uO (w:=(c,x)) (sub hx) h with y | z
  · exact List.mem_append_left _ (List.mem_filter.mpr
      ⟨hx,by simpa only [canSee,List.all_cons,List.all_nil,Bool.and_true] using y⟩)
  · exact List.mem_append_right _ z

end BHPT.PathCase.Engine.Clear
