module
public import BHPT.PathEWindowNoise
public import BHPT.PathFixedAmplification
public import BHPT.PathEPriceFromRoster

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine

theorem CountWindow.noise_normalized (Q : CountWindow)
    {N w d R ε : Rat} (N0 : 0≤N) (w0 : 0<w) (d0 : 0<d) (d1 : d≤1)
    (R0 : 0≤R) (base : N≤R*(w*d)) (ε0 : 0≤ε)
    (p : Q.pinErr≤2*ε*N) (c : Q.coreErr≤15*ε*(N*N)) (g : Q.driftErr≤2*ε*(N*N)) :
    Q.noise w d≤(2*R+17*(R*R))*ε := by
  let W := w*d
  let X := W⁻¹*N
  let Y := W⁻¹
  let Z := (w^2*d^2)⁻¹
  have W0 : 0<W := Rat.mul_pos w0 d0
  have X0 : 0≤X := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr W0)) N0
  have Y0 : 0≤Y := Rat.le_of_lt (Rat.inv_pos.mpr W0)
  have Z0 : 0≤Z := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (Rat.pow_pos w0) (Rat.pow_pos d0)))
  have x : X≤R := by
    apply Rat.le_of_mul_le_mul_right _ W0
    have a := Rat.inv_mul_cancel W (Rat.ne_of_gt W0)
    change N≤R*W at base
    unfold X
    grind only
  have sq := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right x X0) (Rat.mul_le_mul_of_nonneg_left x R0)
  have pin := Rat.mul_le_mul_of_nonneg_left p Y0
  have drift := Rat.mul_le_mul_of_nonneg_left g Z0
  have A0 : 0<w^2*d^2 := Rat.mul_pos (Rat.pow_pos w0) (Rat.pow_pos d0)
  have B0 : 0<w^2*d := Rat.mul_pos (Rat.pow_pos w0) d0
  have a : (w^2*d)⁻¹≤Z := by
    have h := Rat.mul_le_mul_of_nonneg_left d1 (Rat.le_of_lt B0)
    rw [Rat.mul_one] at h
    have h' : w^2*d^2≤w^2*d := by
      simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at h ⊢
      grind only
    apply Rat.le_of_mul_le_mul_right _ B0
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt B0)]
    apply Rat.le_of_mul_le_mul_left _ A0
    unfold Z
    have a := Rat.mul_inv_cancel (w^2*d^2) (Rat.ne_of_gt A0)
    rw [←Rat.mul_assoc (w^2*d^2) (w^2*d^2)⁻¹ (w^2*d),a,Rat.one_mul,Rat.mul_one]
    exact h'
  have c1 := Rat.mul_le_mul_of_nonneg_left c (Rat.le_of_lt (Rat.inv_pos.mpr B0))
  have C0 : 0≤15*ε*(N*N) := Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) ε0) (Rat.mul_nonneg N0 N0)
  have cc := Rat.le_trans c1 (Rat.mul_le_mul_of_nonneg_right a C0)
  have q := rat_add_le (rat_add_le pin cc) drift
  have eq : Z*N*N=X*X := by
    unfold X W Z
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.inv_mul_rev]
    grind only
  have E : Y*(2*ε*N)+Z*(15*ε*(N*N))+Z*(2*ε*(N*N)) =
      2*ε*X+17*ε*(X*X) := by
    have eq' : Y*N=X := rfl
    grind only
  change Q.noise w d≤_ at q
  rw [E] at q
  have lo := Rat.mul_le_mul_of_nonneg_left x (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤2) ε0)
  have hi := Rat.mul_le_mul_of_nonneg_left sq (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤17) ε0)
  exact Rat.le_trans q (by grind only)

end BHPT.PathCase.StageG
