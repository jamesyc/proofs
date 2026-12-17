module
public import BHPT.AtomEdgeLaw

@[expose] public section

namespace BHPT.AtomPrep

open Binary Coins Nibble
variable {v : Nat}

/-- The mean of the final normalized hub load is known independently
of its arrangement. -/
structure LoadProfile (v : Nat) where
  load : Fin v→Rat
  mean : Rat
  mean_exact : ((List.finRange v).map load).sum=(v:Rat)*mean

def LoadProfile.stock (P : LoadProfile v) : Rat := 1-P.mean

def LoadProfile.dev (P : LoadProfile v) (x : Fin v) : Rat := P.load x-P.mean

theorem dev_zero (P : LoadProfile v) : ((List.finRange v).map P.dev).sum=0 := by
  unfold LoadProfile.dev
  rw [rat_sum_map_sub,rat_sum_const,List.length_finRange,P.mean_exact,Rat.sub_self]

def affineVal (P : LoadProfile v) (c b : Rat) (x : Fin v) : Rat := c+b*P.dev x

theorem affine_sum (P : LoadProfile v) (c b : Rat) :
    ((List.finRange v).map (affineVal P c b)).sum=(v:Rat)*c := by
  unfold affineVal
  rw [rat_sum_map_add,rat_sum_const,List.length_finRange,rat_sum_map_scale,dev_zero,Rat.mul_zero,Rat.add_zero]

/-- An affine load law, allowing its directional slope to depend on
the other endpoint. The mixed term has zero mean in either coordinate. -/
def affineJoint (P : LoadProfile v) (A B C : Rat) (e : Directed v) : Rat :=
  affineVal P 1 A e.1+affineVal P B C e.1*P.dev e.2

theorem affine_joint_row (P : LoadProfile v) (A B C : Rat) (x : Fin v) :
    ((List.finRange v).map (fun y => affineJoint P A B C (x,y))).sum=
      (v:Rat)*affineVal P 1 A x := by
  change ((List.finRange v).map (fun y => affineVal P 1 A x+affineVal P B C x*P.dev y)).sum=_
  rw [rat_sum_map_add,rat_sum_const,List.length_finRange,rat_sum_map_scale,dev_zero,Rat.mul_zero,Rat.add_zero]

theorem affine_joint_col (P : LoadProfile v) (A B C : Rat) (y : Fin v) :
    ((List.finRange v).map (fun x => affineJoint P A B C (x,y))).sum=
       (v:Rat)*affineVal P 1 B y := by
  have e : (fun x => affineJoint P A B C (x,y)) =
      fun x => affineVal P 1 A x+P.dev y*affineVal P B C x := by
    funext x
    exact congrArg (affineVal P 1 A x+·) (Rat.mul_comm _ _)
  rw [e,rat_sum_map_add,rat_sum_map_scale,affine_sum,affine_sum]
  unfold affineVal
  grind

def affineEdgeLaw (P : LoadProfile v) (A B C : Rat) (δ : Rat) (δ0 : 0<δ)
    (positive : ∀ y z,δ≤affineJoint P A B C (y,z)) : EdgeLaw v where
  first := affineVal P 1 A
  second := affineVal P 1 B
  joint := affineJoint P A B C
  first_pos x := by
    have h := rat_sum_map_le (List.finRange v) (fun _ => δ) (fun y => affineJoint P A B C (x,y))
      (fun y _ => positive x y)
    rw [rat_sum_const,List.length_finRange,affine_joint_row] at h
    have h' := Rat.le_of_mul_le_mul_left h (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt x.isLt))
    grind
  second_pos y := by
    have h := rat_sum_map_le (List.finRange v) (fun _ => δ) (fun x => affineJoint P A B C (x,y))
      (fun x _ => positive x y)
    rw [rat_sum_const,List.length_finRange,affine_joint_col] at h
    have h' := Rat.le_of_mul_le_mul_left h (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt))
    grind
  joint_nonneg e := Rat.le_trans (Rat.le_of_lt δ0) (positive e.1 e.2)
  row_sum := affine_joint_row P A B C
  col_sum := affine_joint_col P A B C
  first_sum := by rw [affine_sum,Rat.mul_one]
  second_sum := by rw [affine_sum,Rat.mul_one]

def belowJoint (P : LoadProfile v) (a : Rat) (y z : Fin v) : Rat :=
  a*P.load z+(1-a*P.load y)*(1-P.load z)/P.stock

def belowResidual (P : LoadProfile v) (a : Rat) (y z : Fin v) : Rat :=
  1-(P.load y*affineVal P 1 (-a) z+P.load z*affineVal P 1 (-a) y)/2

theorem below_affine (P : LoadProfile v) (a : Rat) (s0 : P.stock≠0) (y z : Fin v) :
    affineJoint P (-a) (-(1-a)/P.stock) (a/P.stock) (y,z)=belowJoint P a y z := by
  have c := Rat.mul_inv_cancel P.stock s0
  change (1-P.mean)*P.stock⁻¹=1 at c
  simp only [affineJoint,affineVal,LoadProfile.dev,belowJoint,Rat.div_def]
  grind

theorem below_residual_symm (P : LoadProfile v) (a : Rat) (s0 : P.stock≠0) (y z : Fin v) :
    belowResidual P a y z=P.stock/2*(belowJoint P a y z+belowJoint P a z y) := by
  have c := Rat.mul_inv_cancel P.stock s0
  have c2 := Rat.mul_inv_cancel (2:Rat) (by decide)
  simp only [belowResidual,belowJoint,affineVal,LoadProfile.dev,Rat.div_def]
  change (1-P.mean)*P.stock⁻¹=1 at c
  change 1-(P.load y*(1+(-a)*(P.load z-P.mean))+P.load z*(1+(-a)*(P.load y-P.mean)))*2⁻¹=
    (1-P.mean)*2⁻¹*_
  grind

theorem below_joint_lower (P : LoadProfile v) (a α : Rat) (s0 : 0<P.stock)
    (s1 : P.stock≤1) (α0 : 0≤α) (a0 : 0≤a) (αa : α≤a) (α1 : α≤1-a)
    (load : ∀ x,0≤P.load x ∧ P.load x≤1) (y z : Fin v) :
    α≤belowJoint P a y z := by
  have s := Rat.le_of_lt (Rat.inv_pos.mpr s0)
  have h := Rat.mul_le_mul_of_nonneg_left s1 α0
  have m := Rat.mul_le_mul_of_nonneg_left (load y).2 a0
  have b : α*P.stock≤1-a*P.load y := by grind
  have c := Rat.mul_le_mul_of_nonneg_right b s
  have d := Rat.mul_inv_cancel P.stock (Rat.ne_of_gt s0)
  have e : α≤(1-a*P.load y)/P.stock := by
    simp only [Rat.div_def]
    rw [Rat.mul_assoc,d,Rat.mul_one] at c
    exact c
  have f := Rat.mul_le_mul_of_nonneg_right αa (load z).1
  have g := Rat.mul_le_mul_of_nonneg_right e (by grind : 0≤1-P.load z)
  unfold belowJoint
  simp only [Rat.div_def] at g ⊢
  have C := Coins.rat_add_le f g
  grind

def belowEdgeLaw (P : LoadProfile v) (a α : Rat) (s0 : 0<P.stock)
    (s1 : P.stock≤1) (α0 : 0<α) (a0 : 0≤a) (αa : α≤a) (α1 : α≤1-a)
    (load : ∀ x,0≤P.load x ∧ P.load x≤1) : EdgeLaw v :=
  affineEdgeLaw P (-a) (-(1-a)/P.stock) (a/P.stock) α α0
    (fun y z => by
      rw [below_affine P a (Rat.ne_of_gt s0)]
      exact below_joint_lower P a α s0 s1 (Rat.le_of_lt α0) a0 αa α1 load y z)

def overJoint (P : LoadProfile v) (a d : Rat) (y z : Fin v) : Rat :=
  1+a*(P.load z-P.load y)/d+(1-a)*(P.mean-P.load z)/P.stock

def overResidual (P : LoadProfile v) (a : Rat) (y z : Fin v) : Rat :=
  P.stock+(1-a)*(P.mean-(P.load y+P.load z)/2)

theorem over_affine (P : LoadProfile v) (a d : Rat) (y z : Fin v) :
    affineJoint P (-a/d) (a/d-(1-a)/P.stock) 0 (y,z)=overJoint P a d y z := by
  simp only [affineJoint,affineVal,LoadProfile.dev,overJoint,Rat.div_def]
  grind

theorem over_residual_symm (P : LoadProfile v) (a d : Rat) (s0 : P.stock≠0) (y z : Fin v) :
    overResidual P a y z=P.stock/2*(overJoint P a d y z+overJoint P a d z y) := by
  have c := Rat.mul_inv_cancel P.stock s0
  have c2 := Rat.mul_inv_cancel (2:Rat) (by decide)
  simp only [overResidual,overJoint,Rat.div_def]
  grind

theorem over_joint_lower (P : LoadProfile v) (a d l : Rat)
    (d0 : 0<d) (a0 : 0≤a) (a1 : a≤1) (s0 : 0<P.stock) (lτ : l≤P.mean)
    (m : 0≤a/d-(1-a)/P.stock)
    (range : ∀ x,l≤P.load x ∧ P.load x≤l+d) (y z : Fin v) :
    1-a≤overJoint P a d y z := by
  have z0 : 0≤P.load z-l := by have := (range z).1; grind
  have y0 : 0≤l+d-P.load y := by have := (range y).2; grind
  have τ0 : 0≤P.mean-l := by grind
  have x0 := Rat.mul_nonneg (Rat.mul_nonneg a0 (Rat.le_of_lt (Rat.inv_pos.mpr d0))) y0
  have q0 := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0≤1-a) (Rat.le_of_lt (Rat.inv_pos.mpr s0))) τ0
  have z1 := Rat.mul_nonneg m z0
  have c := Rat.mul_inv_cancel d (Rat.ne_of_gt d0)
  let X := a*d⁻¹*(l+d-P.load y)
  let Y := (1-a)*P.stock⁻¹*(P.mean-l)
  let Z := (a/d-(1-a)/P.stock)*(P.load z-l)
  have eq : overJoint P a d y z=1-a+X+Y+Z := by
    simp only [overJoint,X,Y,Z,Rat.div_def]
    grind
  rw [eq]
  have X0 : 0≤X := x0
  have Y0 : 0≤Y := q0
  have Z0 : 0≤Z := z1
  grind

def overEdgeLaw (P : LoadProfile v) (a d l : Rat)
    (d0 : 0<d) (a0 : 0≤a) (a1 : a<1) (s0 : 0<P.stock) (lτ : l≤P.mean)
    (m : 0≤a/d-(1-a)/P.stock) (range : ∀ x,l≤P.load x ∧ P.load x≤l+d) : EdgeLaw v :=
  affineEdgeLaw P (-a/d) (a/d-(1-a)/P.stock) 0 (1-a) (by grind) (fun y z => by
    rw [over_affine]
    exact over_joint_lower P a d l d0 a0 (Rat.le_of_lt a1) s0 lτ m range y z)

end BHPT.AtomPrep
