module
public import BHPT.PathChestSupply

@[expose] public section

/-! Closed multipliers for the entire signed correction. They
depend only on reciprocal density bounds, not on the graph size,
the tower height, or the selected orientation. -/
namespace BHPT.PathCase.Engine.Vacancy
open Linear

def starMult (u : Nat) := 9*u*(u*u)
def coneMult (u : Nat) := 4*(u*u + 2*(u*u)*u)*u
def liftMult (u : Nat) := starMult u + coneMult u*(1+starMult u)
def finalMult (u : Nat) := starMult u + liftMult u*(1+starMult u)
def gapMult (u : Nat) := 36*(u*u)
def triangleMult (u k : Nat) := finalMult u*(gapMult u+2*k)

theorem star_mult (d : Rat) (u : Nat) : starRate d u = (starMult u:Rat)*d := by
  simp only [starRate,starMult,Rat.natCast_mul,Rat.natCast_ofNat]
  grind

theorem cone_mult (d : Rat) (u : Nat) : coneRate d u = (coneMult u:Rat)*d := by
  simp only [coneRate,coneMult,squareRate,Rat.natCast_mul,Rat.natCast_add,
    Rat.natCast_ofNat]
  grind

theorem lift_mult (d : Rat) (u : Nat) : liftRate d u = (liftMult u:Rat)*d := by
  rw [liftRate,liftMult,star_mult,cone_mult,Rat.natCast_add,Rat.natCast_mul,
    Rat.natCast_add,Rat.natCast_ofNat]
  grind

theorem final_mult (d : Rat) (u : Nat) : finalRate d u = (finalMult u:Rat)*d := by
  rw [finalRate,finalMult,lastRate,star_mult,lift_mult,Rat.natCast_add,
    Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
  grind

theorem gap_mult (d : Rat) (u : Nat) : gap d u = (gapMult u:Rat)*d := by
  simp only [gap,gapMult,Rat.natCast_mul,Rat.natCast_ofNat]
  grind

theorem triangle_mult (d : Rat) (u k : Nat) :
    triangleGap d u k = (triangleMult u k:Rat)*d := by
  rw [triangleGap,final_mult,rateError,gap_mult,triangleMult,
    Rat.natCast_mul,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
  grind

/-- Sufficient denominator for an error of at most 1/R against
each corrected rate, including the crossing vacancy stock. -/
def precision (k R : Nat) :=
  1 + 3*(2*k^8 + (R+3)*(triangleMult (2*k^8) (k*k) + gapMult (2*k^8)))

def recDensity (k : Nat) := 2*k^8
def orderDensity (k : Nat) := k*k

theorem reciprocal_eq (k : Nat) :
    reciprocalBound k = (recDensity k:Rat) := by
  rw [reciprocalBound,recDensity,Rat.natCast_mul,Rat.natCast_ofNat]

theorem precision_basic {k R t : Nat} (big : precision k R ≤ t) :
    0 < t ∧ 6*k^8 ≤ t := by unfold precision at big;omega

theorem precise_penalty {k R t x : Nat} (big : precision k R ≤ t)
    (cap : x ≤ triangleMult (recDensity k) (k*k)+gapMult (recDensity k)) :
    ((R+3:Nat):Rat)*((x:Rat)*(3*(t:Rat)⁻¹)) ≤ 1 := by
  have h : (R+3)*x*3 ≤ t := by
    have a := Nat.mul_le_mul_left (R+3) cap
    unfold precision at big
    unfold recDensity at a
    omega
  have v := Rat.natCast_pos.mpr (precision_basic big).1
  have a := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h)
    (Rat.le_of_lt (Rat.inv_pos.mpr v))
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt v),Rat.natCast_mul,Rat.natCast_mul,
    Rat.natCast_ofNat] at a
  simp only [Rat.mul_assoc] at a;exact a

theorem penalties {k R t : Nat} (big : precision k R ≤ t) :
    ((R+3:Nat):Rat)*gap (3*(t:Rat)⁻¹) (reciprocalBound k) ≤ 1 ∧
    ((R+3:Nat):Rat)*triangleGap (3*(t:Rat)⁻¹) (reciprocalBound k)
      (orderDensity k) ≤ 1 := by
  rw [reciprocal_eq,gap_mult,triangle_mult]
  exact ⟨precise_penalty big (Nat.le_add_left ..),precise_penalty big (Nat.le_add_right ..)⟩

theorem stable {k R t : Nat} (big : precision k R ≤ t) :
    2*triangleGap (3*(t:Rat)⁻¹) (reciprocalBound k) (orderDensity k) < 1 := by
  have a := (penalties big).2
  have b : (3:Rat) ≤ ((R+3:Nat):Rat) := by
    rw [Rat.natCast_add,Rat.natCast_ofNat]
    have h : 0 ≤ (R:Rat) := Rat.natCast_nonneg; grind
  apply Rat.lt_of_mul_lt_mul_left _ (Rat.natCast_nonneg (a:=R+3))
  rw [scale_permute,Rat.mul_one];grind

end BHPT.PathCase.Engine.Vacancy
