module
public import BHPT.AtomRosterDensityJoin

@[expose] public section

/-! The algebraic joint table and its two marginals are stored
before suppressing exceptional coordinates. In particular the
pin numerator and the rooted ordinary law cannot silently choose
unrelated first marginals at the same old hub. -/
namespace BHPT.AtomPrep
open Binary Coins Nibble
variable {v : Nat}

structure SignedJointLaw (v : Nat) where
  first : Fin v→Rat
  second : Fin v→Rat
  joint : Directed v→Rat
  row_sum : ∀ x,anchorSum (fun y => joint (x,y))=(v:Rat)*first x
  col_sum : ∀ y,anchorSum (fun x => joint (x,y))=(v:Rat)*second y
  first_sum : anchorSum first=(v:Rat)
  second_sum : anchorSum second=(v:Rat)

def SignedJointLaw.affine (P : LoadProfile v) (A B C : Rat) : SignedJointLaw v where
  first := affineVal P 1 A
  second := affineVal P 1 B
  joint := affineJoint P A B C
  row_sum := affine_joint_row P A B C
  col_sum := affine_joint_col P A B C
  first_sum := by rw [anchorSum,affine_sum,Rat.mul_one]
  second_sum := by rw [anchorSum,affine_sum,Rat.mul_one]

def SignedJointLaw.asEdgeLaw (Q : SignedJointLaw v) (δ : Rat) (δ0 : 0<δ)
    (pos : ∀ x y,δ≤Q.joint (x,y)) : EdgeLaw v where
  first := Q.first
  second := Q.second
  joint := Q.joint
  row_sum := Q.row_sum
  col_sum := Q.col_sum
  first_sum := Q.first_sum
  second_sum := Q.second_sum
  joint_nonneg e := Rat.le_trans (Rat.le_of_lt δ0) (pos e.1 e.2)
  first_pos x := by
    have f := rat_sum_map_le (List.finRange v) (fun _ => δ) (fun y => Q.joint (x,y)) (fun y _ => pos x y)
    rw [rat_sum_const,List.length_finRange,←anchorSum,Q.row_sum] at f
    have t := Rat.le_of_mul_le_mul_left f (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt x.isLt))
    grind
  second_pos y := by
    have f := rat_sum_map_le (List.finRange v) (fun _ => δ) (fun x => Q.joint (x,y)) (fun x _ => pos x y)
    rw [rat_sum_const,List.length_finRange,←anchorSum,Q.col_sum] at f
    have t := Rat.le_of_mul_le_mul_left f (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt))
    grind

def SignedJointLaw.below (P : LoadProfile v) (a : Rat) : SignedJointLaw v :=
  .affine P (-a) (-(1-a)/P.stock) (a/P.stock)

def SignedJointLaw.over (P : LoadProfile v) (a d : Rat) : SignedJointLaw v :=
  .affine P (-a/d) (a/d-(1-a)/P.stock) 0

theorem SignedJointLaw.below_first (P : LoadProfile v) (a : Rat) (x y : Fin v) :
    (SignedJointLaw.below P a).first y=PinMerge.belowPinDensity P a x y := rfl

theorem SignedJointLaw.below_joint (P : LoadProfile v) (a : Rat) (s0 : P.stock≠0) (x y : Fin v) :
    (SignedJointLaw.below P a).joint (x,y)=belowJoint P a x y := below_affine P a s0 x y

theorem SignedJointLaw.over_joint (P : LoadProfile v) (a d : Rat) (x y : Fin v) :
    (SignedJointLaw.over P a d).joint (x,y)=overJoint P a d x y := over_affine P a d x y

theorem SignedJointLaw.over_first_formula (P : LoadProfile v) (a d : Rat) (y : Fin v) :
    (SignedJointLaw.over P a d).first y=1+a*(P.mean-P.load y)/d := by
  simp only [SignedJointLaw.over,SignedJointLaw.affine,affineVal,LoadProfile.dev,Rat.div_def]
  grind

theorem SignedJointLaw.over_first_pins (P : LoadProfile v) (α : Rat) (x y : Fin v) :
    (SignedJointLaw.over P (1-α) (P.load x)).first y=PinMerge.overPinDensity P α x y := by
  rw [over_first_formula]
  rfl

theorem SignedJointLaw.over_second_formula (P : LoadProfile v) (a d : Rat) (y : Fin v) :
    (SignedJointLaw.over P a d).second y=1+(a/d-(1-a)/P.stock)*(P.load y-P.mean) := rfl

theorem SignedJointLaw.below_symmetry (P : LoadProfile v) (a : Rat) (p : P.stock≠0) (x y : Fin v) :
    P.stock/2*((SignedJointLaw.below P a).joint (x,y)+(SignedJointLaw.below P a).joint (y,x))=
      belowResidual P a x y := by
  rw [below_joint P a p,below_joint P a p,below_residual_symm P a p]

theorem SignedJointLaw.over_symmetry (P : LoadProfile v) (a d : Rat) (p : P.stock≠0) (x y : Fin v) :
    P.stock/2*((SignedJointLaw.over P a d).joint (x,y)+(SignedJointLaw.over P a d).joint (y,x))=
      overResidual P a x y := by
  rw [over_joint,over_joint,over_residual_symm P a d p]

/-- At an exceptional source the interval's minimum may be above
the full-host mean by the charged positive error; no false exact
inequality between those two quantities is required. -/
theorem over_joint_lower_with_omission (P : LoadProfile v) (a d l e : Rat)
    (d0 : 0<d) (a0 : 0≤a) (a1 : a≤1) (s0 : 0<P.stock)
    (sl : 0≤a/d-(1-a)/P.stock) (le : l≤P.mean+e)
    (x y : Fin v) (up : P.load x≤l+d) (lo : l≤P.load y) :
    1-a-(1-a)*e/P.stock≤overJoint P a d x y := by
  let X := a*d⁻¹*(l+d-P.load x)
  let Y := (1-a)*P.stock⁻¹*(P.mean+e-l)
  let Z := (a/d-(1-a)/P.stock)*(P.load y-l)
  have X0 : 0≤X := Rat.mul_nonneg (Rat.mul_nonneg a0 (Rat.le_of_lt (Rat.inv_pos.mpr d0))) (by grind)
  have Y0 : 0≤Y := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0≤1-a)
    (Rat.le_of_lt (Rat.inv_pos.mpr s0))) (by grind)
  have Z0 : 0≤Z := Rat.mul_nonneg sl (by grind)
  have eq : overJoint P a d x y=(1-a-(1-a)*e/P.stock)+X+Y+Z := by
    have inv := Rat.mul_inv_cancel d (Rat.ne_of_gt d0)
    simp only [overJoint,X,Y,Z,Rat.div_def]
    grind
  rw [eq]
  grind

end BHPT.AtomPrep
