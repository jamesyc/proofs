module
public import BHPT.PathDCheckedFit

@[expose] public section

/-! Translate small normalized E count errors into the actual
CountWindow upper and width checks. The signed drift remains
signed: its negative endpoint reverses the coefficient inequality. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine

theorem path_low_price_le {ε w d : Rat} (e0 : 0≤ε) (e16 : ε≤1/16) (w0 : 0<w) (d0 : 0<d)
    (k n r : Nat) :
    (1-ε)^(k-n)/((1+ε)^k*(w^n*d^r))≤(w^n*d^r)⁻¹ := by
  have α := (path_pow_monotone e0 e16 (k-n)).1
  have β := (path_pow_monotone e0 e16 k).2
  have h0 : 0<1+ε := by grind only
  have hP : 0<(1+ε)^k := Rat.pow_pos h0
  have den : 0<w^n*d^r := Rat.mul_pos (Rat.pow_pos w0) (Rat.pow_pos d0)
  have h : (1-ε)^(k-n)/(1+ε)^k≤1 := by
    apply Rat.le_of_mul_le_mul_right _ hP
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hP),Rat.one_mul]
    exact Rat.le_trans α β
  have r := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr den))
  rw [Rat.one_mul] at r
  simp only [Rat.div_def,Rat.inv_mul_rev] at *
  grind only

def CountWindow.nominal (Q : CountWindow) (w d : Rat) :=
    (w*d)⁻¹*Q.pin + (w^2*d)⁻¹*Q.core

def CountWindow.noise (Q : CountWindow) (w d : Rat) :=
    (w*d)⁻¹*Q.pinErr + (w^2*d)⁻¹*Q.coreErr + (w^2*d^2)⁻¹*Q.driftErr

private theorem e_rel_lower (l A B C p q u v z : Rat) :
    (l*A)*(p-u)+(l*B)*(q-v)-C*z =
      (A*p+B*q)-(A*u+B*v+C*z)-(1-l)*((A*p+B*q)-(A*u+B*v)) := by grind only

private theorem e_rel_upper (h A B C p q u v z : Rat) :
    (h*A)*(p+u)+(h*B)*(q+v)+(h*C)*z =
      (h-1)*((A*p+B*q)+(A*u+B*v+C*z))+((A*p+B*q)+(A*u+B*v+C*z)) := by grind only

theorem CountWindow.normalized_price (Q : CountWindow) {w d ε : Rat}
    (w0 : 0<w) (d0 : 0<d) (e0 : 0≤ε) (e16 : ε≤1/16)
    (p0 : 0≤Q.pinErr) (c0 : 0≤Q.coreErr) (z0 : 0≤Q.driftErr)
    (p1 : Q.pinErr≤Q.pin) (c1 : Q.coreErr≤Q.core)
    (unit : Q.nominal w d+Q.noise w d≤1) :
    Q.nominal w d-Q.noise w d-18*ε≤Q.lower w d (1-ε) (1+ε) ∧
      Q.upper w d (1-ε) (1+ε)≤Q.nominal w d+Q.noise w d+36*ε := by
  let A := (w*d)⁻¹
  let B := (w^2*d)⁻¹
  let C := (w^2*d^2)⁻¹
  have α := path_lock_band (k:=6) (n:=1) (r:=1) w0 d0 e0 e16 (by decide) (by decide)
  have β := path_lock_band (k:=6) (n:=2) (r:=1) w0 d0 e0 e16 (by decide) (by decide)
  have γ := path_lock_band (k:=6) (n:=2) (r:=2) w0 d0 e0 e16 (by decide) (by decide)
  have lowerC : lockPrice w d (1-ε) (1+ε) 2 2≤C :=
    path_low_price_le e0 e16 w0 d0 6 2 2
  have aLo : (1-18*ε)*A≤lockPrice w d (1-ε) (1+ε) 1 1 := by
    simpa only [A,lockPrice,Rat.pow_one] using α.1
  have bLo : (1-18*ε)*B≤lockPrice w d (1-ε) (1+ε) 2 1 := by
    simpa only [B,lockPrice,Rat.pow_one] using β.1
  have aHi : lockPrice w d (1+ε) (1-ε) 1 1≤(1+36*ε)*A := by
    simpa only [A,lockPrice,Rat.pow_one] using α.2
  have bHi : lockPrice w d (1+ε) (1-ε) 2 1≤(1+36*ε)*B := by
    simpa only [B,lockPrice,Rat.pow_one] using β.2
  have cHi : lockPrice w d (1+ε) (1-ε) 2 2≤(1+36*ε)*C := γ.2
  have la := Rat.mul_le_mul_of_nonneg_right aLo (by grind only : 0≤Q.pin-Q.pinErr)
  have lb := Rat.mul_le_mul_of_nonneg_right bLo (by grind only : 0≤Q.core-Q.coreErr)
  have lc := Rat.mul_le_mul_of_nonneg_right lowerC z0
  have ua := Rat.mul_le_mul_of_nonneg_right aHi (by grind only : 0≤Q.pin+Q.pinErr)
  have ub := Rat.mul_le_mul_of_nonneg_right bHi (by grind only : 0≤Q.core+Q.coreErr)
  have uc := Rat.mul_le_mul_of_nonneg_right cHi z0
  have cost := rat_add_le (rat_add_le ua ub) uc
  have ca := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos w0 d0))
  have cb := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (Rat.pow_pos (n:=2) w0) d0))
  have cc := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (Rat.pow_pos (n:=2) w0) (Rat.pow_pos (n:=2) d0)))
  have a := Rat.mul_nonneg ca p0
  have b := Rat.mul_nonneg cb c0
  have c := Rat.mul_nonneg cc z0
  have h18 : 18*ε*((A*Q.pin+B*Q.core)-(A*Q.pinErr+B*Q.coreErr))≤18*ε := by
    change (A*Q.pin+B*Q.core)+(A*Q.pinErr+B*Q.coreErr+C*Q.driftErr)≤1 at unit
    have h : ((A*Q.pin+B*Q.core)-(A*Q.pinErr+B*Q.coreErr))≤1 := by grind only
    have q := Rat.mul_le_mul_of_nonneg_left h (Rat.mul_nonneg (by decide : (0:Rat)≤18) e0)
    rwa [Rat.mul_one] at q
  have h36 := Rat.mul_le_mul_of_nonneg_left unit (Rat.mul_nonneg (by decide : (0:Rat)≤36) e0)
  rw [Rat.mul_one] at h36
  constructor
  · change _≤lockPrice w d (1-ε) (1+ε) 1 1*(Q.pin-Q.pinErr)+
      lockPrice w d (1-ε) (1+ε) 2 1*(Q.core-Q.coreErr)+
        lockPrice w d (1-ε) (1+ε) 2 2*(-Q.driftErr)
    have neg := Rat.neg_le_neg_iff.mpr lc
    rw [←Rat.mul_neg,←Rat.mul_neg] at neg
    have join := rat_add_le (rat_add_le la lb) neg
    rw [Rat.mul_neg,←Rat.sub_eq_add_neg,e_rel_lower] at join
    apply Rat.le_trans _ join
    change _≤_ - (1-(1-18*ε))*_
    have k : 1-(1-18*ε)=18*ε := by grind only
    rw [k]
    change (A*Q.pin+B*Q.core)-(A*Q.pinErr+B*Q.coreErr+C*Q.driftErr)-18*ε≤_
    grind only
  · change lockPrice w d (1+ε) (1-ε) 1 1*(Q.pin+Q.pinErr)+
      lockPrice w d (1+ε) (1-ε) 2 1*(Q.core+Q.coreErr)+
        lockPrice w d (1+ε) (1-ε) 2 2*Q.driftErr ≤_
    rw [e_rel_upper] at cost
    have k : 1+36*ε-1=36*ε := by grind only
    rw [k] at cost
    apply Rat.le_trans cost
    change 36*ε*(Q.nominal w d+Q.noise w d)+(Q.nominal w d+Q.noise w d) ≤ _
    grind only

theorem CountWindow.normalized_fit (Q : CountWindow) {w d ε τ η : Rat}
    (w0 : 0<w) (d0 : 0<d) (e0 : 0≤ε) (e16 : ε≤1/16) (τ0 : 0≤τ)
    (p0 : 0≤Q.pinErr) (c0 : 0≤Q.coreErr) (z0 : 0≤Q.driftErr)
    (p1 : Q.pinErr≤Q.pin) (c1 : Q.coreErr≤Q.core)
    (slack : Q.nominal w d+Q.noise w d+36*ε≤1-τ)
    (width : 2*Q.noise w d+54*ε≤η) :
    Q.upper w d (1-ε) (1+ε)≤1-τ ∧ Q.width w d (1-ε) (1+ε)≤η := by
  have h := Q.normalized_price w0 d0 e0 e16 p0 c0 z0 p1 c1 (by grind only)
  exact ⟨Rat.le_trans h.2 slack,by unfold CountWindow.width; have a:=h.1; have b:=h.2; grind only⟩

end BHPT.PathCase.StageG
