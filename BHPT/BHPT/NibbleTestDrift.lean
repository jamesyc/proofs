module
public import BHPT.NibblePersistentDrift
public import BHPT.NibbleAssembly

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

def driftAllowance (B : Nat) (C E Q : Rat) : Rat :=
  (B:Rat)*C^B*E+2*((B:Rat)+1)*C^B*(B:Rat)*(B:Rat)*Q

/-- Lift the one-factor expected drift and pair-removal error through the
actual full test. Term sizes, not the ambient number of potential
assignments, determine the multiplier. -/
theorem test_drift (S : State G) (T : ProductTest v m) (B : Nat) (C E Q : Rat)
    (c1 : 1≤C) (E0 : 0≤E) (Q0 : 0≤Q) (p : Address v m→Rat)
    (law : ∀ a∈addresses v m,0≤p a ∧ p a≤1)
    (shape : ∀ t∈T,t.length≤B ∧ (t.map Factor.site).Nodup)
    (frozen : ∀ t∈T,∀ f∈t,f.frozen S)
    (box : ∀ t∈T,∀ f∈t,f.Boxed C)
    (linear : ∀ t∈T,∀ f∈t,S.active f.site=true →
      Box (expectation p (addresses v m) (f.read S)-f.ref) E)
    (pairs : ∀ x y,S.active x=true → S.active y=true → x≠y →
      expectation p (addresses v m) (fun ω => indicator (!liveAfter S x ω && !liveAfter S y ω))≤Q) :
    Box (expectation p (addresses v m) (testScore S T)-referenceTest T)
      ((T.length:Rat)*driftAllowance B C E Q) := by
  have c0 : 0≤C := by grind
  let H := driftAllowance B C E Q
  have part t (ht : t∈T) : Box (expectation p (addresses v m) (termScore S t)-referenceProduct t) H := by
    have q := persistent_product_drift S t (frozen t ht) (shape t ht).2 p law C E Q c0 Q0
      (box t ht) (linear t ht) E0 pairs
    have a := (shape t ht).1
    have b : (t.length:Rat)≤(B:Rat) := Rat.natCast_le_natCast.mpr a
    have c := power_exp_growth c1 (show t.length-1≤B by omega)
    have d := power_exp_growth c1 a
    have s0 : 0≤C^B := Rat.pow_nonneg c0
    have s1 : 0≤(t.length:Rat)+1 := Rat.add_nonneg Rat.natCast_nonneg (by decide)
    have lin := Rat.mul_le_mul_of_nonneg_right
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left c Rat.natCast_nonneg)
        (Rat.mul_le_mul_of_nonneg_right b s0)) E0
    have fs : 2*((t.length:Rat)+1)*C^t.length ≤ 2*((B:Rat)+1)*C^B := by
      have z := Rat.mul_le_mul_of_nonneg_left d (Rat.mul_nonneg (by decide : (0:Rat)≤2) s1)
      have x : 2*((t.length:Rat)+1)≤2*((B:Rat)+1) := by grind
      exact Rat.le_trans z (Rat.mul_le_mul_of_nonneg_right x s0)
    have f0 : 0≤2*((B:Rat)+1)*C^B := Rat.mul_nonneg (Rat.mul_nonneg (by decide)
      (Rat.add_nonneg Rat.natCast_nonneg (by decide))) s0
    have g : 2*((t.length:Rat)+1)*C^t.length*(t.length:Rat) ≤ 2*((B:Rat)+1)*C^B*(B:Rat) :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_right fs Rat.natCast_nonneg)
        (Rat.mul_le_mul_of_nonneg_left b f0)
    have h : 2*((t.length:Rat)+1)*C^t.length*(t.length:Rat)*(t.length:Rat) ≤
        2*((B:Rat)+1)*C^B*(B:Rat)*(B:Rat) :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_right g Rat.natCast_nonneg)
        (Rat.mul_le_mul_of_nonneg_left b (Rat.mul_nonneg f0 Rat.natCast_nonneg))
    exact q.weaken (rat_add_le lin (Rat.mul_le_mul_of_nonneg_right h Q0))
  have all := sum_box T _ _ part
  rw [rat_sum_map_sub,rat_sum_const] at all
  unfold testScore referenceTest
  rwa [expectation_sum]

end BHPT.Nibble
