module
public import BHPT.CoinValid

@[expose] public section

namespace BHPT.Coins

variable {α : Type} [DecidableEq α]

def outcomes : List α → List (α→Bool)
  | [] => [fun _ => false]
  | a::L => ((outcomes L).map fun ω => put ω a false)++
    ((outcomes L).map fun ω => put ω a true)

theorem agrees_on_outcomes (p : α→Rat) (L : List α) (f g : (α→Bool)→Rat)
    (h : ∀ ω∈outcomes L, f ω=g ω) : expectation p L f=expectation p L g := by
  induction L generalizing f g with
  | nil => exact h _ (by simp [outcomes])
  | cons a L ih =>
    unfold expectation
    rw [ih (fun ω => f (put ω a false)) (fun ω => g (put ω a false)),ih
      (fun ω => f (put ω a true)) (fun ω => g (put ω a true))]
    · intro ω hw
      exact h _ (List.mem_append_right _ (List.mem_map.mpr ⟨ω,hw,rfl⟩))
    · intro ω hw
      exact h _ (List.mem_append_left _ (List.mem_map.mpr ⟨ω,hw,rfl⟩))

theorem value_in_means (p : α→Rat) (L : List α) (f : (α→Bool)→Rat)
    {ω : α→Bool} (hω : ω∈outcomes L) : f ω ∈ allMeans p L f := by
  induction L generalizing f ω with
  | nil =>
    have h : ω = (fun _ => false) := List.mem_singleton.mp hω
    rw [h]
    exact List.mem_cons_self ..
  | cons a L ih =>
    rcases List.mem_append.mp hω with h|h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (ih _ hu))
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (ih _ hu))

theorem exp_lt_const_has_sample (p : α→Rat) (L : List α)
    (event : (α→Bool)→Bool)
    (bound : expectation p L (fun ω => indicator (event ω)) < 1) :
    ∃ ω∈outcomes L, event ω=false := by
  classical
  apply Classical.byContradiction
  intro bad
  have all ω (hω : ω∈outcomes L) : indicator (event ω)=(1:Rat) := by
    cases h : event ω
    · exact False.elim (bad ⟨ω,hω,h⟩)
    · simp [indicator]
  have e := agrees_on_outcomes p L (fun ω => indicator (event ω)) (fun _ => 1) all
  rw [exp_const] at e
  rw [e] at bound
  exact Rat.lt_irrefl bound

/-- An exact finite union bound. The events can share all their coins. -/
theorem union_bound {β : Type} (p : α→Rat) (L : List α)
    (law : ∀ a∈L, 0≤p a ∧ p a≤1) (tests : List β) (bad : β→(α→Bool)→Bool) :
    expectation p L (fun ω => indicator (tests.any (fun t => bad t ω))) ≤
      (tests.map fun t => expectation p L (fun ω => indicator (bad t ω))).sum := by
  induction tests with
  | nil =>
    change expectation p L (fun _ => 0)≤0
    rw [exp_const]
    exact Rat.le_refl
  | cons t tests ih =>
    have hpoint (ω : α→Bool) :
        indicator ((t::tests).any (fun u => bad u ω)) ≤
          indicator (bad t ω)+indicator (tests.any (fun u => bad u ω)) := by
      cases h : bad t ω <;> cases k : tests.any (fun u => bad u ω) <;>
        simp only [List.any_cons,h,k,Bool.true_or,Bool.false_or,indicator,ite_true] <;> grind
    have base := exp_mono p L law _ _ hpoint
    rw [exp_add] at base
    exact Rat.le_trans base (Rat.add_le_add_left.mpr ih)

theorem simultaneously {β : Type} (p : α→Rat) (L : List α)
    (law : ∀ a∈L, 0≤p a ∧ p a≤1) (tests : List β) (bad : β→(α→Bool)→Bool)
    (sumSmall : (tests.map fun t => expectation p L (fun ω => indicator (bad t ω))).sum<1) :
    ∃ ω∈outcomes L, ∀ t∈tests, bad t ω=false := by
  have ub := union_bound p L law tests bad
  have small : expectation p L (fun ω => indicator (tests.any (fun t => bad t ω)))<1 := by grind
  obtain ⟨ω,hω,no⟩ := exp_lt_const_has_sample p L _ small
  refine ⟨ω,hω,?_⟩
  intro t ht
  have ng := List.any_eq_false.mp no t ht
  cases h : bad t ω <;> simp_all

end BHPT.Coins
