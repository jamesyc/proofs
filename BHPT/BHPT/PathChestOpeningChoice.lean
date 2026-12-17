module
public import BHPT.PathChestOpeningPool

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep

variable {c d k b : Nat}


variable {ι : Type} {A : List ι}

structure Pool (U : Orders c d k) (b : Nat) (A : List ι) (r : ι → Nat) where
  pool : List ι
  nd : pool.Nodup
  real : pool ⊆ A
  exact_size : pool.length = 2*U.rows b
  rich : ∀ i∈pool,4*U.slack b ≤ r i

def establish (U : Orders c d k) (large : U.threshold ≤ b)
    (nd : A.Nodup) (sz : A.length ≤ 2*hostOrder b)
    (r : ι → Nat) (upper : ∀ i∈A, r i ≤ hostOrder b)
    (stock : hostBudget b ≤ 162*c*(A.map r).sum) :
    Pool U b A r := by
  let W := fertile U b r A
  have p : 2*U.rows b ≤ W.length := by
    have h : 4*U.slack b < W.length := fertile_count U large sz r upper stock
    have := U.rounds b
    omega
  have seen := List.take_subset (2*U.rows b) W
  exact ⟨W.take (2*U.rows b),(List.take_sublist ..).nodup (nd.filter _),
    fun _ hi => (List.mem_filter.mp (seen hi)).1,
    by rw [List.length_take,Nat.min_eq_left p],
    fun _ hi => of_decide_eq_true (List.mem_filter.mp (seen hi)).2⟩

/-- The pool can be set before any adverse outcomes. At most one
permitted quota of entire rows can be lost, and still at least a
full quota of paths survives in every retained row. -/
theorem Pool.usable {U : Orders c d k} {r : ι → Nat}
    (W : Pool U b A r) (alive : ι → Bool) (after : ι → Nat)
    (dead : (W.pool.filter fun i => !alive i).length ≤ U.rows b)
    (loss : ∀ i∈W.pool, alive i → r i ≤ after i + U.slack b) :
    ∃ Z : List ι,Z.Nodup ∧ Z ⊆ W.pool ∧ Z.length = U.rows b ∧
      ∀ i∈Z,alive i ∧ U.rows b ≤ after i := by
  have p (L : List ι) :
      (L.filter alive).length+(L.filter (fun i => !alive i)).length=L.length := by
    induction L with
    | nil => rfl
    | cons j L ih =>
      cases h : alive j <;> simp [h] <;> omega
  have z := p W.pool
  rw [W.exact_size] at z
  let T := W.pool.filter alive
  have m : U.rows b ≤ T.length := by unfold T;omega
  have sub := List.take_subset (U.rows b) T
  refine ⟨T.take (U.rows b),(List.take_sublist ..).nodup (W.nd.filter _),
    fun _ hi => (List.mem_filter.mp (sub hi)).1,by rw [List.length_take,Nat.min_eq_left m],?_⟩
  intro i h
  obtain ⟨real,ok⟩ := List.mem_filter.mp (sub h)
  have := loss i real ok
  have := W.rich i real
  have := U.rounds b
  exact ⟨ok,by omega⟩

end BHPT.PathCase.StageG
