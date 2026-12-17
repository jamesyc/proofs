module
public import BHPT.PathChestExactProfile

@[expose] public section

namespace BHPT.PathCase
open Engine Linear Engine.Cascade Engine.Measure
variable {b j t P Q r H k a : Nat} {C : Chest b j} {p : Rat} {δ : Role → Rat}
  {L : List (Triangle b)}

/-! Convert an additive labeled estimate into the two relative
task inequalities. On a side it suffices to use the larger rate
p·δ_z in place of p·δ_z·δ_other. -/

def chestSlope (k t : Nat) := 50000*(k*k)*(k*t)

theorem amplify {q d m : Rat}
    (floor : 1 ≤ (k:Rat)*t*q) (q0 : 0 ≤ q)
    (level : chestSlope k t ≤ a) (base : 0 < a)
    (x : Small (50*((k:Rat)*k)*b) ((a:Rat)*(m-d))) :
    301*d ≤ 301*m+q*b ∧
    300*m ≤ 300*d+q*b := by
  have a0 := Rat.natCast_pos.mpr base
  have b0 := Rat.natCast_nonneg (a:=b)
  have kk := Rat.natCast_nonneg (a:=k*k)
  rw [Rat.natCast_mul] at kk
  have first := lt_scale floor (Rat.mul_nonneg
    (show (0:Rat) ≤ 50000 by decide) kk)
  have second := rt (Rat.natCast_le_natCast.mpr level) q0
  simp only [chestSlope,Rat.natCast_mul,Rat.natCast_ofNat] at second
  have limit : 50000*((k:Rat)*k) ≤ a*q := by grind only
  have gap := rt limit b0
  have pos := Rat.mul_nonneg kk b0
  have left := x.lo
  have right := x.hi
  constructor <;> apply Rat.le_of_mul_le_mul_left _ a0 <;> grind only

theorem amplify_task {q m : Rat}
    (floor : 1 ≤ (k:Rat)*t*q) (q0 : 0 ≤ q)
    (level : chestSlope k t ≤ a) (base : 0 < a)
    (x : Small (50*((k:Rat)*k)*b) ((a:Rat)*(m-q*b))) :
    300*(q*b) ≤ 301*m ∧ 300*m ≤ 301*(q*b) := by
  have ⟨l,h⟩ := amplify floor q0 level base x
  constructor <;> grind only

theorem amplify_side {q d m : Rat}
    (floor : 1 ≤ (k:Rat)*t*q) (q0 : 0 ≤ q)
    (level : chestSlope k t ≤ a) (base : 0 < a)
    (x : Small (50*((k:Rat)*k)*b) ((a:Rat)*(m-d*b))) (le : d ≤ q) :
    300*m ≤ 301*(q*b) := by
  have h := (amplify floor q0 level base x).2
  have z := rt le (Rat.natCast_nonneg (a:=b))
  grind only

theorem mixed_floor {f : Rat} (wide : 1 ≤ (k:Rat)*p)
    (mark : 1 ≤ (t:Rat)*f) : 1 ≤ (k:Rat)*t*(p*f) := by
  have low := multiply wide mark (by decide) (show 0 ≤ k*p by grind only)
  grind only

end BHPT.PathCase
