module
public import BHPT.SmallCoreMaskGrowing

@[expose] public section

/-! Ordered factorial moments for nonnegative real-valued weights
bounded by one (implemented with exact Rat). This avoids real
exponentials in the adaptive sample-expansion estimate. -/
namespace BHPT.SmallCore.SampleFactorial

/-- Ordered distinct-index products. The factor k+1 inserts the first
position into any of the k+1 places of the product. -/
def moment : List Rat→Nat→Rat
  | _,0 => 1
  | [],_+1 => 0
  | a::L,k+1 => moment L (k+1)+(k+1:Nat)*a*moment L k

@[simp] theorem moment_zero (L : List Rat) : moment L 0=1 := by cases L <;> rfl

theorem moment_nonneg (L : List Rat) (positive : ∀ a∈L,0≤a) (k : Nat) : 0≤moment L k := by
  induction L generalizing k with
  | nil => cases k <;> simp [moment] <;> decide +kernel
  | cons a L ih =>
    cases k with
    | zero => rw [moment_zero]; decide
    | succ k =>
      simp only [moment]
      have tail : ∀ x∈L,0≤x := fun x h => positive x (List.mem_cons_of_mem _ h)
      have A := ih tail (k+1)
      have B := ih tail k
      have r : (0:Rat)≤((k+1:Nat):Rat) := Rat.natCast_nonneg
      exact Rat.add_nonneg A (Rat.mul_nonneg (Rat.mul_nonneg r (positive a List.mem_cons_self)) B)

theorem sum_nonneg (L : List Rat) (positive : ∀ a∈L,0≤a) : 0≤L.sum := by
  induction L with
  | nil => decide
  | cons a L ih =>
    exact Rat.add_nonneg (positive a List.mem_cons_self) (ih (fun x h => positive x (List.mem_cons_of_mem _ h)))

/-- Removing one already used position loses at most one unit of
available mass. Proven from the exact list recursion. -/
theorem descent (L : List Rat) (bounds : ∀ a∈L,0≤a ∧ a≤1) (k : Nat) :
    (L.sum-(k:Rat))*moment L k≤moment L (k+1) := by
  induction L generalizing k with
  | nil =>
    cases k with
    | zero => decide +kernel
    | succ k => simp [moment,Rat.mul_zero]
  | cons a L ih =>
    have tail : ∀ x∈L,0≤x ∧ x≤1 := fun x h => bounds x (List.mem_cons_of_mem _ h)
    have a0 := (bounds a List.mem_cons_self).1
    have a1 := (bounds a List.mem_cons_self).2
    cases k with
    | zero =>
      simp only [List.sum_cons,moment_zero,moment]
      push_cast
      have h := ih tail 0
      simp only [moment_zero,Rat.mul_one] at h
      push_cast at h
      grind
    | succ j =>
      have p := ih tail (j+1)
      have q := ih tail j
      have cast : ((j+1:Nat):Rat)=(j:Rat)+1 := by push_cast; rfl
      have m0 := moment_nonneg L (fun x h => (tail x h).1) j
      have front : (0:Rat)≤((j+1:Nat):Rat)*a := Rat.mul_nonneg Rat.natCast_nonneg a0
      have adjust : L.sum+a-((j+1:Nat):Rat)≤L.sum-(j:Rat) := by rw [cast]; grind
      have t := Rat.mul_le_mul_of_nonneg_right adjust m0
      have u := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans t q) front
      simp only [List.sum_cons,moment]
      push_cast at p u ⊢
      grind

theorem mass_power_lower (L : List Rat) (bounds : ∀ a∈L,0≤a ∧ a≤1)
    (k : Nat) (s : Rat) (s0 : 0≤s) (enough : s+(k:Rat)≤L.sum) :
    s^k≤moment L k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have edit : s+(k:Rat)≤L.sum := by push_cast at enough; grind
    have P := ih edit
    have d := descent L bounds k
    have cost : s≤L.sum-(k:Rat) := by grind
    have Step := moment_nonneg L (fun a h => (bounds a h).1) k
    have a := Rat.mul_le_mul_of_nonneg_right P s0
    have b := Rat.mul_le_mul_of_nonneg_right cost Step
    rw [Rat.pow_succ]
    apply Rat.le_trans a
    exact Rat.le_trans (by rw [Rat.mul_comm]; exact b) d

/-- First-order binomial bound, over normalized nonnegative Rat. -/
theorem one_new_mass (a x : Rat) (a0 : 0≤a) (x0 : 0≤x) (n : Nat) :
    x^(n+1)+((n+1:Nat):Rat)*a*x^n≤(a+x)^(n+1) := by
  induction n with
  | zero => simp only [Rat.pow_zero]; grind
  | succ n ih =>
    have both := Rat.add_nonneg a0 x0
    have pn : 0≤x^n := Rat.pow_nonneg x0
    have nCast : (0:Rat)≤((n+1:Nat):Rat) := Rat.natCast_nonneg
    have loose := Rat.mul_le_mul_of_nonneg_right ih both
    have extra := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg nCast a0) a0) pn
    rw [Rat.pow_succ (a+x),Rat.pow_succ x (n+1),Rat.pow_succ x n]
    rw [Rat.pow_succ x n] at loose
    push_cast at loose extra ⊢
    grind

theorem mass_power_upper (L : List Rat) (positive : ∀ a∈L,0≤a) (k : Nat) :
    moment L k≤L.sum^k := by
  induction L generalizing k with
  | nil => cases k <;> simp [moment,Rat.pow_succ,Rat.mul_zero]
  | cons a L ih =>
    cases k with
    | zero => simp
    | succ k =>
      have tail : ∀ x∈L,0≤x := fun x h => positive x (List.mem_cons_of_mem _ h)
      have a0 := positive a List.mem_cons_self
      have m := Rat.mul_le_mul_of_nonneg_left (ih tail k)
        (Rat.mul_nonneg (Rat.natCast_nonneg (a:=k+1)) a0)
      have e : moment L (k+1)+((k+1:Nat):Rat)*a*moment L k≤
          L.sum^(k+1)+((k+1:Nat):Rat)*a*L.sum^k := by
        have h := ih tail (k+1)
        grind
      exact Rat.le_trans e (one_new_mass a L.sum a0 (sum_nonneg L tail) k)

end BHPT.SmallCore.SampleFactorial
