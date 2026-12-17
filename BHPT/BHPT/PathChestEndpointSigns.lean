module
public import BHPT.PathChestRoutingStock

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore

variable {v g t h f l m : Nat} {J : FProgram v g t} {G : Graph v}
  {side : Fin v → Bool} {P3 : List (Fin v × Fin v)}

/-! The discrepancy of every live label is calculated from E's
physical edges and the immutable endpoints, before any F choice.
This separates the parity, the side total and the size test. -/

theorem signed_mod (s : Fin v → Bool) (x a b : Fin v) (d : a ≠ b) :
    signedEndpoints s x a b % 2 = ((point x a + point x b : Nat) : Int) % 2 := by
  by_cases p : x=a
  · subst x
    simp [signedEndpoints,point,d]
    split <;> decide
  by_cases q : x=b
  · subst x
    simp [signedEndpoints,point,p]
    split <;> decide
  simp [signedEndpoints,point,p,q]

theorem physical_mod (s : Fin v → Bool) (x : Fin v) (A : List (Edge v)) :
    signedStock s x A % 2 = (edgeIncidence x A : Int) % 2 := by
  rw [edgeIncidence_eq_sum]
  unfold signedStock
  induction A with
  | nil => rfl
  | cons e A ih =>
    have p := signed_mod s x e.low e.high e.low_ne_high
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    omega

theorem request_mod (s : Fin v → Bool) (x : Fin v) (J : FProgram v g t) :
    signedJobs s x (requestsOf J) % 2 = (endIncidence x (requestsOf J) : Int) % 2 := by
  unfold requestsOf signedJobs endIncidence
  induction List.finRange t with
  | nil => rfl
  | cons i A ih =>
    have p := signed_mod s x _ _ (J.apart i)
    simp only [List.map_cons,List.sum_cons]
    omega

theorem parity_start (x : Fin v)
    (parity : edgeIncidence x G.edges % 2 =
      (endIncidence x P3 + endIncidence x (requestsOf J)) % 2) :
    initialRow J G side P3 x % 2 = 0 := by
  rw [initialRow_eq,FDiscrepancy]
  have h := physical_mod side x G.edges
  have d := request_mod side x J
  omega

end BHPT.PathCase.StageG
