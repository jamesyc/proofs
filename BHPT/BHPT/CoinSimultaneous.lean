module
public import BHPT.CoinTests

@[expose] public section

namespace BHPT.Coins

variable {α : Type} [DecidableEq α]

structure TailTest (α : Type) where
  sample : (α→Bool)→Rat
  width : α→Rat
  scale : Rat
  slack : Rat
  power : Nat
  scaleNonneg : 0≤scale
  slackNonneg : 0≤slack
  powerPos : 0<power

def TailTest.bad (p : α→Rat) (L : List α) (t : TailTest α) (ω : α→Bool) : Bool :=
  decide (t.slack≤t.sample ω-expectation p L t.sample)

def TailTest.cost (t : TailTest α) : Rat := (1+t.scale*(t.slack/(t.power:Rat)))^t.power

def TailTest.Certified (t : TailTest α) (L : List α) : Prop :=
  (∀ a∈L, HasWidth t.sample a (t.width a)) ∧
  (∀ a∈L, t.scale*t.width a≤1/2) ∧
  (L.map fun a => 2*(t.scale*t.width a)*(t.scale*t.width a)).sum≤1/2

theorem TailTest.fail_bound (p : α→Rat) (L : List α) (nd : L.Nodup)
    (law : ∀ a∈L, 0≤p a ∧ p a≤1) (t : TailTest α) (cert : t.Certified L) :
    t.cost*expectation p L (fun ω => indicator (t.bad p L ω))≤2 :=
  bounded_differences p L nd t.sample t.width law cert.1 t.scale t.slack
    t.scaleNonneg t.slackNonneg t.power t.powerPos cert.2.1 cert.2.2

/-- A single outcome pays all the tail tests. It suffices to give one common
budget per test; no independence between the tests is required. -/
theorem joint_tails (p : α→Rat) (L : List α) (nd : L.Nodup)
    (law : ∀ a∈L, 0≤p a ∧ p a≤1)
    (tests : List (TailTest α)) (cert : ∀ t∈tests, t.Certified L)
    (cost : ∀ t∈tests, 4*(tests.length:Rat)+1≤t.cost) :
    ∃ ω∈outcomes L, ∀ t∈tests, t.sample ω-expectation p L t.sample<t.slack := by
  let M := (tests.length:Rat)
  let C := 4*M+1
  let budget : Rat := 2/C
  have m0 : 0≤M := Rat.natCast_nonneg
  have c0 : 0<C := by dsimp [C]; grind
  have cb : budget*C=2 := Rat.div_mul_cancel (Rat.ne_of_gt c0)
  have each t (ht : t∈tests) : expectation p L (fun ω => indicator (t.bad p L ω))≤budget := by
    let u := expectation p L (fun ω => indicator (t.bad p L ω))
    have u0 : 0≤u := exp_indicator_nonneg p L law _
    have h : C≤t.cost := cost t ht
    have prod := Rat.mul_le_mul_of_nonneg_right h u0
    have m := t.fail_bound p L nd law (cert t ht)
    have le := Rat.le_trans prod m
    rw [← cb,Rat.mul_comm C u] at le
    exact Rat.le_of_mul_le_mul_right le c0
  have together := rat_sum_map_le tests _ (fun _ => budget) each
  rw [rat_sum_const] at together
  have cc : M*budget<1 := by
    rw [← Rat.mul_lt_mul_right c0]
    have h : M*budget*C = 2*M := by grind
    rw [h,Rat.one_mul]
    dsimp [C]
    grind
  obtain ⟨ω,hw,pass⟩ := simultaneously p L law tests (TailTest.bad p L)
    (by have hh := together; change _ ≤ M*budget at hh; grind)
  refine ⟨ω,hw,?_⟩
  intro t ht
  apply Rat.not_le.mp
  intro e
  have pass' := pass t ht
  unfold TailTest.bad at pass'
  rw [decide_eq_true e] at pass'
  contradiction

end BHPT.Coins
