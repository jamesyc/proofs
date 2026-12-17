module
public import BHPT.NibblePairCharge

@[expose] public section

/-! The exact P1 physical-density compensation for uniform last
steps. Both old parity classes of ordinary parent occur: the L-parent
case shifts by 2k, and its whole mass eL is paid in the denominator.
No independent-slot or clipping statement is inferred from P1. -/

namespace BHPT.PathCase.PTilt
open BHPT.Coins BHPT.Nibble

variable {N : Nat}

def avg (f : Fin N → Rat) : Rat := ((List.finRange N).map f).sum/(N:Rat)

theorem avg_const (n0 : 0<N) (a : Rat) : avg (fun _ : Fin N => a) = a := by
  rw [avg,rat_sum_const,List.length_finRange]
  have n : (N:Rat)≠0 := Rat.ne_of_gt (Rat.natCast_pos.mpr n0)
  rw [Rat.mul_comm _ a,Rat.div_def,Rat.mul_assoc,Rat.mul_inv_cancel _ n,Rat.mul_one]

theorem avg_add (a b : Fin N → Rat) : avg (fun x => a x+b x) = avg a+avg b := by
  unfold avg
  rw [rat_sum_map_add]
  simp only [Rat.div_def,Rat.add_mul]

theorem avg_neg (a : Fin N → Rat) : avg (fun x => -a x) = -avg a := by
  unfold avg
  have e := rat_sum_map_scale (List.finRange N) a (-1)
  have n (x : Rat) : -1*x = -x := by grind
  simp only [n] at e
  rw [e,Rat.div_def,Rat.neg_mul,Rat.div_def]


theorem avg_sub (a b : Fin N → Rat) : avg (fun x => a x-b x) = avg a-avg b := by
  simpa only [Rat.sub_eq_add_neg,avg_neg] using avg_add a (fun x => -b x)

theorem avg_scale (a : Fin N → Rat) (t : Rat) : avg (fun x => t*a x) = t*avg a := by
  unfold avg
  rw [rat_sum_map_scale]
  simp only [Rat.div_def,Rat.mul_assoc]

theorem avg_div (a : Fin N → Rat) (t : Rat) : avg (fun x => a x/t) = avg a/t := by
  have e : (fun x => a x/t) = (fun x => t⁻¹*a x) := funext fun x => by
    rw [Rat.div_def,Rat.mul_comm]
  rw [e,avg_scale,Rat.div_def,Rat.mul_comm]

structure Input (N : Nat) where
  positive : 0<N
  normal : Rat
  pathMass : Rat
  endMass : Rat
  LMass : Rat
  normal_pos : 0<normal
  LMass_nonneg : 0≤LMass
  spine : Fin N → Fin N → Rat
  symm : ∀ x y,spine x y=spine y x
  normalized : avg (fun x => avg (spine x))=1
  endpointBias : Fin N → Rat
  bias_zero : avg endpointBias=0

namespace Input
variable (A : Input N)

def Theta (x : Fin N) : Rat := avg (A.spine x)

def shift (x : Fin N) : Rat :=
  ((A.pathMass+A.endMass)*(A.Theta x-1)-A.endpointBias x)/(A.normal+A.LMass)

def tilt (y z : Fin N) : Rat :=
  ((A.pathMass+A.endMass)*(A.spine y z-1)-A.endpointBias y-A.endpointBias z
    -A.LMass*(A.shift y+A.shift z))/A.normal

def altered (J : Fin N → Fin N → Rat) (y z : Fin N) : Rat :=
  J y z+A.tilt y z-A.shift y+A.shift z

theorem shift_mass (x : Fin N) :
    A.shift x*(A.normal+A.LMass) =
      (A.pathMass+A.endMass)*(A.Theta x-1)-A.endpointBias x := by
  unfold shift
  exact Rat.div_mul_cancel (Rat.ne_of_gt (by have p := A.normal_pos; have q := A.LMass_nonneg; grind))

theorem tilt_mass (x y : Fin N) :
    A.tilt x y*A.normal =
      (A.pathMass+A.endMass)*(A.spine x y-1)-A.endpointBias x-A.endpointBias y
        -A.LMass*(A.shift x+A.shift y) := by
  unfold tilt
  exact Rat.div_mul_cancel (Rat.ne_of_gt A.normal_pos)

theorem shift_mean : avg A.shift=0 := by
  unfold shift
  rw [avg_div,avg_sub,avg_scale,avg_sub,avg_const A.positive,A.bias_zero]
  change ((A.pathMass+A.endMass)*(avg (fun x => avg (A.spine x))-1)-0)/(A.normal+A.LMass) = 0
  rw [A.normalized]
  grind

theorem tilt_symm (x y : Fin N) : A.tilt x y=A.tilt y x := by
  unfold tilt
  rw [A.symm x y]
  grind

theorem tilt_row (x : Fin N) : avg (A.tilt x)=A.shift x := by
  unfold tilt
  rw [avg_div,avg_sub,avg_sub,avg_sub,avg_scale,avg_sub,avg_scale,avg_add,
    avg_const A.positive,avg_const A.positive,avg_const A.positive,A.bias_zero, A.shift_mean]
  have h := A.shift_mass x
  have f : ((A.pathMass+A.endMass)*(avg (A.spine x)-1)-A.endpointBias x-0-A.LMass*(A.shift x+0))
      = A.shift x*A.normal := by
    change _ = _ at h
    unfold Theta at h
    grind
  rw [f,Rat.div_def,Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt A.normal_pos),Rat.mul_one]

theorem tilt_column (x : Fin N) : avg (fun y => A.tilt y x)=A.shift x := by
  have e : (fun y => A.tilt y x) = A.tilt x := funext fun y => A.tilt_symm y x
  rw [e,A.tilt_row]

/-- The old primary rows are exactly preserved. -/
theorem altered_row (J : Fin N → Fin N → Rat) (x : Fin N) :
    avg (A.altered J x) = avg (J x) := by
  unfold altered
  rw [avg_add,avg_sub,avg_add,A.tilt_row,avg_const A.positive,A.shift_mean]
  grind

/-- The old secondary columns change by exactly twice the row shift. -/
theorem altered_column (J : Fin N → Fin N → Rat) (x : Fin N) :
    avg (fun y => A.altered J y x) = avg (fun y => J y x)+2*A.shift x := by
  unfold altered
  rw [avg_add,avg_sub,avg_add,A.tilt_column,A.shift_mean,avg_const A.positive]
  grind

theorem altered_symmetric (J : Fin N → Fin N → Rat) (x y : Fin N) :
    (A.altered J x y + A.altered J y x)/2 =
      (J x y+J y x)/2 + A.tilt x y := by
  unfold altered
  rw [A.tilt_symm y x]
  grind

/-- The exact aggregate ordinary physical density after the uniform
marked steps. The stock coefficients are precisely m,p,e,eL. -/
theorem physical_conservation (x y : Fin N) :
    A.normal*(A.spine x y+A.tilt x y)+A.endMass+A.endpointBias x+A.endpointBias y+
      A.LMass*(A.shift x+A.shift y) =
        (A.normal+A.pathMass+A.endMass)*A.spine x y-A.pathMass := by
  have e := A.tilt_mass x y
  grind

end Input
end BHPT.PathCase.PTilt
