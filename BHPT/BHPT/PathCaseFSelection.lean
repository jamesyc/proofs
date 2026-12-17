module
public import BHPT.PathCaseFModes

@[expose] public section

/-! Deterministic selection of a surviving compatible J1 request:
pay the actual earlier requests and the actual guest rows made
unavailable at one of the two discrepancy sites. -/

namespace BHPT.PathCase.FSelection

variable {g : Nat} {I : Type}

theorem length_flat_upper (A : List α) (B : α→List β) (cap : Nat)
    (h : ∀ i∈A,(B i).length≤cap) :
    (A.flatMap B).length≤A.length*cap := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have b := h a (by simp)
    have w := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

/-- Indexed requests are immutable even when their displayed endpoint
pair agrees with another guest's pair. A request is chosen outside
the whole actual spent list and outside every blocked guest row. -/
theorem choose_request (J rem spent : List I) (nd : J.Nodup) (stock : J.Perm (rem++spent))
    (guest : I→Fin g) (legal : I→Bool) (blocked : List (Fin g)) (cap : Nat)
    (perGuest : ∀ i,(J.filter fun x => guest x==i).length≤cap)
    (enough : spent.length+blocked.length*cap < (J.filter legal).length) :
    ∃ x∈rem, legal x=true ∧ guest x∉blocked := by
  let W := blocked.flatMap fun i => J.filter fun x => guest x==i
  have hW := length_flat_upper blocked _ cap (fun i _ => perGuest i)
  have B : (spent++W).length<(J.filter legal).length := by
    rw [List.length_append]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hW _) enough
  obtain ⟨i,m,h⟩ := exists_mem_outside (nd.filter _) B
  have t := List.mem_filter.mp m
  have eq := List.mem_append.mp (stock.subset t.1)
  have rem := eq.resolve_right (fun z => h (List.mem_append_left _ z))
  refine ⟨i,rem,t.2,?_⟩
  intro b
  exact h (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨guest i,b,List.mem_filter.mpr ⟨t.1,beq_self_eq_true _⟩⟩))

theorem saturated_count (L : List α) (load : α→Nat) (cap : Nat) :
    (L.filter fun a => decide (cap≤load a)).length*cap≤(L.map load).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.filter_cons]
    by_cases h : cap≤load a
    · simp only [h,decide_true,ite_true,List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul]
      omega
    · simp only [h,decide_false,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons]
      exact Nat.le_trans ih (Nat.le_add_left ..)

theorem saturation_budget (L : List α) (load : α→Nat) (cap ceiling total : Nat)
    (gross : (L.map load).sum≤total) (room : total<(ceiling+1)*cap) :
    (L.filter fun a => decide (cap≤load a)).length≤ceiling := by
  have d : (L.filter fun a => decide (cap≤load a)).length*cap < (ceiling+1)*cap :=
    Nat.lt_of_le_of_lt (Nat.le_trans (saturated_count L load cap) gross) room
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right d)

theorem actual_remaining (J rem spent : List I) (sub : J.Perm (rem++spent))
    (good : I→Bool) :
    (J.filter good).length≤(rem.filter good).length+spent.length := by
  have q := (sub.filter good).length_eq
  rw [List.filter_append,List.length_append] at q
  rw [q]
  exact Nat.add_le_add_left (List.length_filter_le ..) _

end BHPT.PathCase.FSelection
