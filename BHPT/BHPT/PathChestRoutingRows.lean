module
public import BHPT.PathChestRoutingCosts

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore

variable {v g t h f l m : Nat} {J : FProgram v g t} {G : Graph v}
  {side : Fin v → Bool} {P3 : List (Fin v × Fin v)}

def jobsOf (J : FProgram v g t) (a : Fin g) :=
  (List.finRange t).filter (fun i => J.guest i == a)

def goodRows (J : FProgram v g t) (x y : Fin v) :=
  (List.finRange g).filter (fun i => J.free i x && J.free i y)

def goodJobs (J : FProgram v g t) (x y : Fin v) :=
  (List.finRange t).filter (fun i => J.free (J.guest i) x && J.free (J.guest i) y)

/-- Each eligible row credits its own separate list of original
requests, not just one compatible endpoint pair. -/
theorem rows_count (x y : Fin v)
    (lower : ∀ a, g ≤ 2*(jobsOf J a).length) :
    (goodRows J x y).length*g ≤ 2*(goodJobs J x y).length := by
  let A := goodRows J x y
  let U := A.flatMap (jobsOf J)
  have estimate (T : List (Fin g)) : T.length*g ≤ 2*(T.flatMap (jobsOf J)).length := by
    induction T with
    | nil => simp
    | cons a T ih =>
      rw [List.length_cons,Nat.succ_mul,List.flatMap_cons,List.length_append]
      have z := lower a
      omega
  have d : A.Nodup := (List.nodup_finRange _).filter _
  have nd : U.Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun a _ => (List.nodup_finRange _).filter _,?_⟩
    refine d.imp fun {a b} ne i hi k hk e => ?_
    subst k
    exact ne ((beq_iff_eq.mp (List.mem_filter.mp hi).2).symm.trans
      (beq_iff_eq.mp (List.mem_filter.mp hk).2))
  have sub : U ⊆ goodJobs J x y := by
    intro i hi
    obtain ⟨a,ha,hk⟩ := List.mem_flatMap.mp hi
    have e : J.guest i = a := beq_iff_eq.mp (List.mem_filter.mp hk).2
    exact List.mem_filter.mpr ⟨List.mem_finRange _,by rw [e];exact (List.mem_filter.mp ha).2⟩
  exact Nat.le_trans (estimate A) (Nat.mul_le_mul_left 2 (nd.length_le_of_subset sub))

theorem RoutingMargins.opportunities (u : RoutingMargins v g h l f m) (x y : Fin v)
    (lower : ∀ a, g ≤ 2*(jobsOf J a).length)
    (r : g ≤ l*(goodRows J x y).length) :
    v*m + 2*(24*h*m+2*m)*g < (goodJobs J x y).length := by
  apply Nat.lt_of_mul_lt_mul_left (a:=2*l)
  refine Nat.lt_of_lt_of_le u.pairs ?_
  calc
    _ ≤ l*(goodRows J x y).length*g := Nat.mul_le_mul_right _ r
    _ = l*((goodRows J x y).length*g) := Nat.mul_assoc ..
    _ ≤ l*(2*(goodJobs J x y).length) := Nat.mul_le_mul_left _ (rows_count x y lower)
    _ = _ := by ac_rfl

end BHPT.PathCase.StageG
