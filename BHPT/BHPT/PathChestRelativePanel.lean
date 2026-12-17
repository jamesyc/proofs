module
public import BHPT.PathChestRelativeCorrection

@[expose] public section

/-! Price every edge using coarse degrees for solving the triangle
projection problem, but retain the sharpened relative estimate on
crossing holes for the pair tests. -/
namespace BHPT.PathCase.Engine.Vacancy
open Linear
variable {b a m k t R : Nat} {E A T : ArcStock b} {M I O V : List (Fin b)}
  {p ρ d : Rat} {v : Data b}

structure Damped (v : Data b) (k t : Nat) (IO OI : Sheets b)
    (U : Pages b) (W : Volume b) : Prop where
  crossing : Corrected v ((v.ρ*levelGap k t)) IO OI
  density : Fractional v (orderDensity k) (levelFee k t) IO OI U W
  lower : (v.ρ*levelGap k t) < v.ρ
  upper : v.ρ + (v.ρ*levelGap k t) < 1

theorem gap_less (big : precision k R ≤ t) : levelGap k t < 1 := by
  have g := (penalties big).1
  have n := Rat.natCast_le_natCast.mpr (by omega : 3 ≤ R+3)
  rw [Rat.natCast_ofNat] at n
  unfold levelGap
  apply Classical.byContradiction
  intro z
  have h := Rat.mul_le_mul_of_nonneg_left ((show 1 ≤ gap (3*(t:Rat)⁻¹) (reciprocalBound k) by grind))
    (Rat.natCast_nonneg (a:=R+3))
  rw [Rat.mul_one] at h
  grind

theorem build_damped (q : Layer E a m p d M I O)
    (h : 6 ≤ a) (pos : 0 < m) (big : precision k R ≤ t)
    (hp : 0 ≤ p ∧ p ≤ 1) (thick : 1 ≤ k*p)
    (r0 : 0 < ρ) (save : 2*ρ ≤ 1)
    (ok : Valid T) (nd : T.Nodup) (balance : Balanced T)
    (core : onCore (sites M) T)
    (left : Regular T M I p (3*(t:Rat)⁻¹))
    (right : Regular T M O p (3*(t:Rat)⁻¹))
    (deep : Regular T I I p (ρ*(3*(t:Rat)⁻¹))) :
    ∃ IO OI U W, Damped ⟨T,I,O,p,ρ⟩ k t IO OI U W := by
  have r : 0 ≤ ρ ∧ ρ ≤ 1 := ⟨Rat.le_of_lt r0,by grind⟩
  have p0 := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (precision_basic big).1))
  have z := current q (by omega) pos ok left right hp thick r
    (Rat.mul_nonneg (by decide) p0) (enough big)
  have full := linear_balance ok nd balance core q.simple q.step.part
  have f := Precise.mk z deep
  obtain ⟨IO,OI,l⟩ := f.scaled
  obtain ⟨U,W,H⟩ := given_vacancies (valid_rate q h hp thick save) z (f.broad l)
    full (gap_zero z.budget z.density) (stable big)
  have y := Rat.mul_lt_mul_of_pos_left (gap_less big) r0
  rw [Rat.mul_one] at y
  have w0 : ρ+ρ*levelGap k t < 1 := by grind
  exact ⟨IO,OI,U,W,l,H,y,w0⟩

end BHPT.PathCase.Engine.Vacancy
