module
public import BHPT.AtomStockPaintP
public import BHPT.PathCaseTilt

@[expose] public section

namespace BHPT.AtomPrep

open Binary Coins Nibble PathCase.PTilt
variable {v : Nat}

private theorem avg_to_sum {f : Fin v→Rat} {x : Rat} (v0 : 0<v) (e : avg f=x) :
    anchorSum f=(v:Rat)*x := by
  have a := congrArg (fun t : Rat => t*(v:Rat)) e
  change (anchorSum f/(v:Rat))*(v:Rat)=x*(v:Rat) at a
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr v0)),Rat.mul_comm x] at a
  exact a

private theorem sum_to_avg {f : Fin v→Rat} {x : Rat} (v0 : 0<v) (e : anchorSum f=(v:Rat)*x) :
    avg f=x := by
  change anchorSum f/(v:Rat)=x
  rw [e,Rat.mul_comm (v:Rat) x,Rat.div_def,Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0)),Rat.mul_one]

/-- The P1 correction is applied to the common signed law before
any small exceptional coordinates are repaired. Thus the formal
physical balance uses the right common untruncated symmetrization. -/
def SignedJointLaw.pathAlter (J : SignedJointLaw v) (A : Input v) : SignedJointLaw v where
  first := J.first
  second := fun y => J.second y+2*A.shift y
  joint p := A.altered (fun x y => J.joint (x,y)) p.1 p.2
  row_sum x := by
    apply avg_to_sum A.positive
    rw [A.altered_row]
    exact sum_to_avg A.positive (J.row_sum x)
  col_sum y := by
    apply avg_to_sum A.positive
    rw [A.altered_column]
    have q := sum_to_avg A.positive (J.col_sum y)
    rw [q]
  first_sum := J.first_sum
  second_sum := by
    have E : avg (fun y => J.second y + 2 * A.shift y)=1 := by
      rw [avg_add,avg_scale,A.shift_mean,
        sum_to_avg A.positive (J.second_sum.trans (Rat.mul_one _).symm),Rat.mul_zero,Rat.add_zero]
    exact (avg_to_sum A.positive E).trans (Rat.mul_one _)

theorem SignedJointLaw.path_alter_preserves_primary (J : SignedJointLaw v) (A : Input v) :
    (J.pathAlter A).first=J.first := rfl

theorem SignedJointLaw.path_alter_secondary (J : SignedJointLaw v) (A : Input v) (y : Fin v) :
    (J.pathAlter A).second y=J.second y+2*A.shift y := rfl

theorem SignedJointLaw.path_alter_symmetric (J : SignedJointLaw v) (A : Input v) (x y : Fin v) :
    ((J.pathAlter A).joint (x,y)+(J.pathAlter A).joint (y,x))/2=
      (J.joint (x,y)+J.joint (y,x))/2+A.tilt x y :=
  A.altered_symmetric (fun a b => J.joint (a,b)) x y

theorem SignedJointLaw.path_physical_exact (J : SignedJointLaw v) (A : Input v) (S : Rat)
    (r : Fin v→Fin v→Rat) (common : ∀ x y,(J.joint (x,y)+J.joint (y,x))/2=A.spine x y)
    (mass : A.normal+A.pathMass+A.endMass=S)
    (residual : ∀ x y,r x y=S*A.spine x y) (x y : Fin v) :
    A.normal*(((J.pathAlter A).joint (x,y)+(J.pathAlter A).joint (y,x))/2)+
      A.endMass+A.endpointBias x+A.endpointBias y+A.LMass*(A.shift x+A.shift y)=r x y-A.pathMass := by
  rw [J.path_alter_symmetric,common,residual,←mass]
  exact A.physical_conservation x y

private theorem avg_signed_box (f : Fin v→Rat) (v0 : 0<v) (L : Rat) (h : ∀ y,Box (f y) L) :
    Box (avg f) L := by
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  have a := sum_box (List.finRange v) f (fun _ => L) (fun y _ => h y)
  rw [rat_sum_const,List.length_finRange] at a
  have b := a.mul (show Box (v:Rat)⁻¹ (v:Rat)⁻¹ from ⟨by grind,Rat.le_refl⟩)
  have c := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  have e : (v:Rat)*L*(v:Rat)⁻¹=L := by grind
  rw [e] at b
  exact b

namespace PathTiltEnvelope

def shiftBound (A : Input v) (L V : Rat) :=
  ((A.pathMass+A.endMass)*L+V)/(A.normal+A.LMass)

def jointBound (A : Input v) (L V : Rat) :=
  ((A.pathMass+A.endMass)*L+2*V+A.LMass*(2*shiftBound A L V))/A.normal

theorem quantitative (A : Input v) (L V : Rat) (_L0 : 0≤L) (_V0 : 0≤V)
    (mass0 : 0≤A.pathMass+A.endMass) (h : ∀ x y,Box (A.spine x y-1) L)
    (b : ∀ x,Box (A.endpointBias x) V) :
    (∀ y,Box (A.shift y) (shiftBound A L V)) ∧
    (∀ x y,Box (A.tilt x y) (jointBound A L V)) := by
  have d : 0<A.normal+A.LMass := by have a := A.normal_pos; have c := A.LMass_nonneg; grind
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr d)
  have invN := Rat.le_of_lt (Rat.inv_pos.mpr A.normal_pos)
  have m : Box (A.pathMass+A.endMass) (A.pathMass+A.endMass) := ⟨by grind,Rat.le_refl⟩
  have r (x : Fin v) : Box (A.Theta x-1) L := by
    have h' := avg_signed_box (fun y => A.spine x y-1) A.positive L (h x)
    rw [avg_sub,avg_const A.positive] at h'
    exact h'
  have s (x : Fin v) : Box (A.shift x) (shiftBound A L V) :=
    ((m.mul (r x)).sub (b x)).mul (show Box (A.normal+A.LMass)⁻¹ (A.normal+A.LMass)⁻¹ from
      ⟨by grind,Rat.le_refl⟩)
  refine ⟨s,fun x y => ?_⟩
  have mL : Box A.LMass A.LMass := ⟨by have t := A.LMass_nonneg; grind,Rat.le_refl⟩
  have h' := (((m.mul (h x y)).sub (b x)).sub (b y)).sub (mL.mul ((s x).add (s y)))
  have e : ((A.pathMass+A.endMass)*L+V+V)+
      A.LMass*(shiftBound A L V+shiftBound A L V)=
      (A.pathMass+A.endMass)*L+2*V+A.LMass*(2*shiftBound A L V) := by grind
  rw [e] at h'
  exact h'.mul (show Box A.normal⁻¹ A.normal⁻¹ from ⟨by grind,Rat.le_refl⟩)

theorem stable_joint (A : Input v) (J : SignedJointLaw v) (good : Fin v→Bool)
    (δ M L V : Rat) (bounds : ∀ x y,good x=true→good y=true→δ≤J.joint (x,y) ∧ J.joint (x,y)≤M)
    (sh : ∀ y,Box (A.shift y) (shiftBound A L V))
    (ti : ∀ x y,Box (A.tilt x y) (jointBound A L V))
    (small : jointBound A L V+2*shiftBound A L V≤δ/2) :
    ∀ x y,good x=true→good y=true→δ/2≤(J.pathAlter A).joint (x,y) ∧
      (J.pathAlter A).joint (x,y)≤M+δ/2 := by
  intro x y hx hy
  have r := bounds x y hx hy
  have d := ((ti x y).sub (sh x)).add (sh y)
  have dx := d.1
  have dy := d.2
  have e : (J.pathAlter A).joint (x,y)=J.joint (x,y)+(A.tilt x y-A.shift x+A.shift y) := by
    simp only [SignedJointLaw.pathAlter,Input.altered]
    grind
  have c := Rat.div_mul_cancel (a:=δ) (by decide : (2:Rat)≠0)
  rw [e]
  exact ⟨by grind,by grind⟩

end PathTiltEnvelope
end BHPT.AtomPrep
