module
public import BHPT.CoinTests
public import BHPT.NibblePairCharge

@[expose] public section

/-! Finite conditional multiplication for fixed schedules of assigned
proposal rounds and repairs. The transition is allowed to depend on
the entire previous history (take the state to include all that
history). Failed histories are integrated as zero, not conditioned away. -/
namespace BHPT.PathCase
open BHPT.Coins BHPT.Nibble
variable {S : Type}

structure BoundedStep (S : Type) where
  trial : S→List (S×Rat)
  guard : S→S→Bool
  limit : Rat
  limit0 : 0≤limit
  nonnegative : ∀ s a,a∈trial s→0≤a.2
  chance : ∀ s,((trial s).map (fun a=>if guard s a.1 then a.2 else 0)).sum≤limit

def survivingMass : List (BoundedStep S)→S→Rat
  | [],_ => 1
  | t::T,s => ((t.trial s).map fun a=>if t.guard s a.1 then a.2*survivingMass T a.1 else 0).sum

private theorem step_prod_nonnegative (T : List (BoundedStep S)) :
    0≤(T.map BoundedStep.limit).prod := by
  induction T with
  | nil => exact (by decide : (0:Rat)≤1)
  | cons a T ih => exact Rat.mul_nonneg a.limit0 ih

theorem surviving_mass_capped (T : List (BoundedStep S)) (s : S) :
    survivingMass T s≤(T.map BoundedStep.limit).prod := by
  induction T generalizing s with
  | nil => exact Rat.le_refl
  | cons a A ih =>
    let c := (A.map BoundedStep.limit).prod
    let g (x : S×Rat) := if a.guard s x.1 then x.2 else 0
    have base := rat_sum_map_le (a.trial s)
      (fun x=>if a.guard s x.1 then x.2*survivingMass A x.1 else 0)
      (fun x=>c*g x) (by
        intro x hx
        have n := a.nonnegative s x hx
        have u := Rat.mul_le_mul_of_nonneg_left (ih x.1) n
        cases hh : a.guard s x.1
        · simp [g,hh,Rat.mul_zero]
        · simpa only [g,hh,ite_true,Rat.mul_comm c] using u)
    rw [rat_sum_map_scale] at base
    change _≤a.limit*c
    have g0 : 0≤c := step_prod_nonnegative A
    apply Rat.le_trans base
    rw [Rat.mul_comm a.limit c]
    exact Rat.mul_le_mul_of_nonneg_left (a.chance s) g0

theorem surviving_mass_floor (T : List (BoundedStep S)) (s : S)
    (q : Rat) (q0 : 0≤q)
    (floor : ∀ t∈T,∀ s,q≤((t.trial s).map (fun a=>if t.guard s a.1 then a.2 else 0)).sum) :
    q^T.length≤survivingMass T s := by
  induction T generalizing s with
  | nil => rw [List.length_nil,Rat.pow_zero]; exact Rat.le_refl
  | cons a A ih =>
    let g (x : S×Rat) := if a.guard s x.1 then x.2 else 0
    have f (s : S) := ih s (fun t ht=>floor t (by simp [ht]))
    have base := rat_sum_map_le (a.trial s) (fun x=>q^A.length*g x)
      (fun x=>if a.guard s x.1 then x.2*survivingMass A x.1 else 0) (by
        intro x hx
        have n := a.nonnegative s x hx
        have u := Rat.mul_le_mul_of_nonneg_left (f x.1) n
        cases h : a.guard s x.1
        · simp [g,h,Rat.mul_zero]
        · simpa only [g,h,ite_true,Rat.mul_comm (q^A.length)] using u)
    rw [rat_sum_map_scale] at base
    change q^(A.length+1)≤_
    rw [Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (floor a (by simp) s) (Rat.pow_nonneg q0)) base

end BHPT.PathCase
