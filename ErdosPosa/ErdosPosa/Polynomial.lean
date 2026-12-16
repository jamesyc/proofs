module
public import ErdosPosa.ExchangeTheorem
public import ErdosPosa.Grid
public import ErdosPosa.Density

@[expose] public section
namespace ErdosPosa

def PolynomialBound (f : Nat → Nat) : Prop :=
  ∃ c a : Nat, ∀ h : Nat, f h ≤ c*(h+1)^a

theorem PolynomialBound.of_const (c : Nat) : PolynomialBound (fun _ => c) :=
  ⟨c,0,fun _ => by simp⟩

theorem PolynomialBound.identity : PolynomialBound id :=
  ⟨1,1,fun _ => by simp⟩

theorem PolynomialBound.add {f g : Nat → Nat} (hf : PolynomialBound f) (hg : PolynomialBound g) :
    PolynomialBound (fun h => f h+g h) := by
  obtain ⟨a,p,hf⟩ := hf
  obtain ⟨b,q,hg⟩ := hg
  refine ⟨a+b,p+q,fun h => ?_⟩
  rw [Nat.add_mul]
  have hm : ∀ u v : Nat, u ≤ v → (h+1)^u ≤ (h+1)^v :=
    fun u v hv => Nat.pow_le_pow_right (by omega) hv
  exact Nat.add_le_add (Nat.le_trans (hf h) (Nat.mul_le_mul_left a (hm _ _ (by omega))))
    (Nat.le_trans (hg h) (Nat.mul_le_mul_left b (hm _ _ (by omega))))

theorem PolynomialBound.mul {f g : Nat → Nat} (hf : PolynomialBound f) (hg : PolynomialBound g) :
    PolynomialBound (fun h => f h*g h) := by
  obtain ⟨a,p,hf⟩ := hf
  obtain ⟨b,q,hg⟩ := hg
  refine ⟨a*b,p+q,fun h => ?_⟩
  rw [Nat.pow_add]
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul (hf h) (hg h)

theorem PolynomialBound.pow {f : Nat → Nat} (hf : PolynomialBound f) (p : Nat) :
    PolynomialBound (fun h => f h ^ p) := by
  induction p with
  | zero => simpa using of_const 1
  | succ p ih => simpa only [Nat.pow_succ] using ih.mul hf

theorem PolynomialBound.comp {f g : Nat → Nat} (hf : PolynomialBound f) (hg : PolynomialBound g) :
    PolynomialBound (fun h => f (g h)) := by
  obtain ⟨c,a,h⟩ := hf
  have hh := (of_const c).mul ((hg.add (of_const 1)).pow a)
  obtain ⟨u,v,hu⟩ := hh
  exact ⟨u,v,fun i => Nat.le_trans (h (g i)) (hu i)⟩

theorem gridOrder_poly : PolynomialBound gridOrder := by
  have side := ((PolynomialBound.of_const 2).mul PolynomialBound.identity).add
    (PolynomialBound.of_const 1)
  change PolynomialBound (fun h => (2*h+1)*(2*h+1))
  exact side.mul side

def exchangeCoefficient (b M m : Nat) :=
  (2*exchangeHalf b+1)*(15*M+2*m) +
    (2*(exchangeD b*exchangeD b)+2)*(2*exchangeHalf b)

theorem log_budget_twelve (w : Nat) : logBudget (12*w) ≤ 5*logBudget w := by
  have h : 12*w+1 ≤ 2*(2*(2*(2*(w+1)))) := by omega
  have hcore := log2_mono_for_density h
  rw [Nat.log2_two_mul (by omega),Nat.log2_two_mul (by omega),
    Nat.log2_two_mul (by omega),Nat.log2_two_mul (by omega)] at hcore
  unfold logBudget
  omega

theorem exchange_cost_bound (b M w m : Nat) :
    exchangeCost b M w m ≤ exchangeCoefficient b M m * logBudget w := by
  let L := logBudget w
  have hL : 0 < L := by simp [L,logBudget]
  have hcw : logBudget (12*w) ≤ 5*L := log_budget_twelve w
  have hMul := Nat.mul_le_mul_left (3*M) hcw
  have hv : 3*(M*logBudget (12*w))+2*m ≤ (15*M+2*m)*L := by
    rw [Nat.add_mul]
    have h₁ : 3*(M*logBudget (12*w)) ≤ (15*M)*L := by
      have he : (3:Nat)*5 = 15 := by decide
      calc
        3*(M*logBudget (12*w)) = (3*M)*logBudget (12*w) := by ac_rfl
        _ ≤ (3*M)*(5*L) := hMul
        _ = (3*5)*(M*L) := by ac_rfl
        _ = (15*M)*L := by rw [he,Nat.mul_assoc]
    exact Nat.add_le_add h₁ (Nat.le_mul_of_pos_right _ hL)
  let A := (2*exchangeHalf b+1)
  let E := 15*M+2*m
  let B := (2*(exchangeD b*exchangeD b)+2)*(2*exchangeHalf b)
  change max (A*(3*(M*logBudget (12*w))+2*m)) B ≤ (A*E+B)*L
  rw [Nat.add_mul (A*E) B L]
  apply Nat.max_le.mpr
  constructor
  · have hh := Nat.mul_le_mul_left A hv
    change A*(3*(M*logBudget (12*w))+2*m) ≤ A*(E*L) at hh
    rw [← Nat.mul_assoc A E L] at hh
    exact Nat.le_trans hh (Nat.le_add_right _ _)
  · exact Nat.le_trans (Nat.le_mul_of_pos_right B hL) (Nat.le_add_left _ _)

theorem exchangeCoeff_poly {b M m : Nat → Nat}
    (hb : PolynomialBound b) (hM : PolynomialBound M) (hm : PolynomialBound m) :
    PolynomialBound (fun h => exchangeCoefficient (b h) (M h) (m h)) := by
  have two := PolynomialBound.of_const 2
  have one := PolynomialBound.of_const 1
  have hd := two.mul ((PolynomialBound.of_const 6).mul hb)
  have hl := ((PolynomialBound.of_const 16).mul hb).mul (hd.mul hd)
  have ht := ((PolynomialBound.of_const 8).mul hd).mul hl
  have hh := (((PolynomialBound.of_const 8).mul hd).mul ht).mul hl
  exact ((two.mul hh).add one).mul (((PolynomialBound.of_const 15).mul hM).add (two.mul hm))
    |>.add (((two.mul (hd.mul hd)).add two).mul (two.mul hh))

end ErdosPosa
