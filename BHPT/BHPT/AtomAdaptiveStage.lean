module
public import BHPT.AtomAnchorCalibration
public import BHPT.MartingaleVariance

@[expose] public section

namespace BHPT.AtomPrep

open Coins Nibble
variable {v : Nat}

/-- A genuinely multiway conditional distribution derived from a
history-dependent reveal. Each step is centered on its own
conditional mean. Its variance allowance may depend on the past. -/
structure AnchorStage (v : Nat) (p s : Rat) where
  reveal : RevealStep v p
  jump : Trace v→Fin v→Int
  variance : Trace v→Rat
  variance0 : ∀ h,0≤variance h
  within : ∀ h x,((jump h x).natAbs:Rat)*s≤1/2
  center : ∀ h,anchorSum (fun x => reveal.mass h x*(jump h x:Rat))=0
  second : ∀ h,anchorSum (fun x => reveal.mass h x*(jump h x:Rat)*(jump h x:Rat))≤variance h

def AnchorStage.credit {p s : Rat} (A : AnchorStage v p s) (h : Trace v) : Rat :=
  2*s*s*A.variance h

def AnchorStage.price {p s : Rat} (A : AnchorStage v p s) (h : Trace v) : Rat :=
  1+A.credit h

theorem AnchorStage.credit0 {p s : Rat} (A : AnchorStage v p s) (s0 : 0≤s)
    (h : Trace v) : 0≤A.credit h :=
  Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) s0) s0) (A.variance0 h)

theorem AnchorStage.price_pos {p s : Rat} (A : AnchorStage v p s) (s0 : 0≤s)
    (h : Trace v) : 0<A.price h := by
  have e := A.credit0 s0 h
  unfold AnchorStage.price
  grind

theorem AnchorStage.moment_bound {p s : Rat} (A : AnchorStage v p s) (s0 : 0≤s)
    (h : Trace v) :
    anchorSum (fun x => A.reveal.mass h x*(1+s)^A.jump h x)≤A.price h := by
  let mass := A.reveal.mass h
  let j (x : Fin v) : Rat := A.jump h x
  have s2 : 0≤2*s*s := Rat.mul_nonneg (Rat.mul_nonneg (by decide) s0) s0
  have pt x : mass x*(1+s)^A.jump h x≤mass x+(s*(mass x*j x)+(2*s*s)*(mass x*j x*j x)) := by
    have b := Rat.mul_le_mul_of_nonneg_left (Martingale.power_exact_quadratic (A.jump h x) s s0 (A.within h x))
      (A.reveal.nonneg h x)
    change _≤mass x*(1+j x*s+2*s*s*j x*j x) at b
    grind
  unfold anchorSum
  have r := rat_sum_map_le (List.finRange v) _ _ (fun x _ => pt x)
  rw [rat_sum_map_add,rat_sum_map_add,rat_sum_map_scale,rat_sum_map_scale] at r
  have m := A.reveal.total h
  have c := A.center h
  change ((List.finRange v).map mass).sum=1 at m
  change ((List.finRange v).map (fun x => mass x*j x)).sum=0 at c
  rw [m,c,Rat.mul_zero,Rat.zero_add] at r
  have q := Rat.mul_le_mul_of_nonneg_left (A.second h) s2
  exact Rat.le_trans r (Rat.add_le_add_left.mpr q)

end BHPT.AtomPrep
