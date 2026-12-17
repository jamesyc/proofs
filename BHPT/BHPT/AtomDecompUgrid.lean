module
public import BHPT.AtomDecompTbundle
public import BHPT.AtomPinJointChoose
public import BHPT.DyadicTailScale

@[expose] public section

/-! A rational moment with an arbitrary incoming shift. Only the
finitely many possible next increments and widths have to lie on
the chosen grid. The incoming shift need not be on that grid. -/
namespace BHPT.AtomPrep.PinSample.Meter
open Coins Nibble Martingale RatBounds

def burn (l d : Rat) := 2*(l*d)*(l*d)

def price (l : Rat) (D : List Rat) := (D.map (fun d => 1+burn l d)).prod

def total (l : Rat) (D : List Rat) := (D.map (burn l)).sum

theorem burn_pos (l d : Rat) : 0≤burn l d := by
  have h : 0≤(l*d)*(l*d) := by
    rcases Rat.le_total (a:=0) (b:=l*d) with t|t
    · exact Rat.mul_nonneg t t
    · have a : 0≤-(l*d) := by grind
      simpa only [Rat.neg_mul,Rat.mul_neg,Rat.neg_neg] using Rat.mul_nonneg a a
  unfold burn
  grind

theorem join_price (l : Rat) (A B : List Rat) : price l (A++B)=price l A*price l B := by
  induction A with
  | nil => exact (Rat.one_mul _).symm
  | cons x A ih =>
    change (1+burn l x)*price l (A++B)=((1+burn l x)*price l A)*price l B
    rw [ih,Rat.mul_assoc]

theorem total_pos (l : Rat) (D : List Rat) : 0≤total l D :=
  sum_nonneg _ _ (fun d _ => burn_pos l d)

theorem price_pos (l : Rat) (D : List Rat) : 0<price l D := by
  induction D with
  | nil => change (0:Rat)<1; decide
  | cons d D ih =>
    have h := burn_pos l d
    exact Rat.mul_pos (by grind : 0<1+burn l d) ih

theorem price_slack (l : Rat) (D : List Rat) (ok : total l D≤1) :
    (1-total l D)*price l D ≤ 1 := by
  induction D with
  | nil => change (1-(0:Rat))*1≤1; grind
  | cons d D ih =>
    change burn l d + total l D≤1 at ok
    have b0 := burn_pos l d
    have p0 := total_pos l D
    have h := Rat.mul_nonneg b0 (Rat.add_nonneg b0 p0)
    have u : (1-(burn l d+total l D))*(1+burn l d) ≤ 1-total l D := by grind
    change (1-(burn l d+total l D))*((1+burn l d)*price l D)≤1
    rw [←Rat.mul_assoc]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right u (Rat.le_of_lt (price_pos ..))) (ih (by grind))

theorem price_two (l : Rat) (D : List Rat) (ok : total l D≤1/2) : price l D≤2 := by
  have s := price_slack l D (by grind)
  have m := Rat.mul_le_mul_of_nonneg_right
    (by grind : 1/2≤1-total l D) (Rat.le_of_lt (price_pos l D))
  grind

structure Grid where
  k : Nat
  positive : 0<k
  l : Rat
  l0 : 0≤l

namespace Grid
variable (G : Grid)

def step := G.l/(G.k:Rat)
def rise (x : Rat) := (1+G.step)^(Coins.cut G.k x)
def accurate (x : Rat) := ((Coins.cut G.k x:Int):Rat)=(G.k:Rat)*x
theorem step_nonneg : 0≤G.step := Rat.mul_nonneg G.l0
  (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr G.positive)))
theorem scaled : G.step*(G.k:Rat)=G.l := Rat.div_mul_cancel
  (Rat.ne_of_gt (Rat.natCast_pos.mpr G.positive))
theorem base : 0<1+G.step := by have := G.step_nonneg; grind
theorem rise_pos (x : Rat) : 0<G.rise x := Rat.zpow_pos G.base
theorem zero : G.rise 0=1 := by
  rw [rise,Coins.cut,Rat.mul_zero,show (0:Rat).floor=0 by decide,Rat.zpow_zero]

theorem mono {x y} (xy : x≤y) : G.rise x≤G.rise y :=
  int_power_mono _ G.step_nonneg (Rat.floor_monotone
    (Rat.mul_le_mul_of_nonneg_left xy Rat.natCast_nonneg))

theorem shift (x h : Rat) (exactStep : G.accurate h) :
    G.rise (x+h)=G.rise x*G.rise h := by
  have a : Coins.cut G.k (x+h)=Coins.cut G.k x+Coins.cut G.k h := by
    change (((G.k:Rat)*(x+h)).floor: Int)=_
    rw [Rat.mul_add,←show ((Coins.cut G.k h:Int):Rat)=(G.k:Rat)*h from exactStep,Rat.floor_add_intCast]
    rfl
  rw [rise,a,Rat.zpow_add (Rat.ne_of_gt G.base)]
  rfl

theorem nat_scale {d : Rat} (exactWidth : G.accurate d) (small : 0≤d) :
    ((Coins.cut G.k d).toNat:Rat)=(G.k:Rat)*d := by
  have h : 0≤(Coins.cut G.k d:Rat) := by
    rw [show (Coins.cut G.k d:Rat)=(G.k:Rat)*d from exactWidth]
    exact Rat.mul_nonneg Rat.natCast_nonneg small
  have e : ((Coins.cut G.k d).toNat:Int)=Coins.cut G.k d :=
    Int.toNat_of_nonneg (Rat.intCast_nonneg.mp h)
  rw [←Rat.intCast_natCast,e]
  exact exactWidth

theorem quadratic {x d : Rat} (ok : G.accurate x) (pay : G.accurate d)
    (d0 : 0≤d) (tiny : G.l*d≤1/2) (cap : Box x d) :
    G.rise x≤1+G.l*x+burn G.l d := by
  let n := (Coins.cut G.k d).toNat
  let a := Coins.cut G.k x
  have ns : (n:Rat)=(G.k:Rat)*d := G.nat_scale pay d0
  have as' : (a:Rat)=(G.k:Rat)*x := ok
  have lo : -(n:Int)≤a := by
    rw [←Rat.intCast_le_intCast,Rat.intCast_neg,Rat.intCast_natCast,ns,as',←Rat.mul_neg]
    exact Rat.mul_le_mul_of_nonneg_left cap.1 Rat.natCast_nonneg
  have hi : a≤(n:Int) := by
    rw [←Rat.intCast_le_intCast,Rat.intCast_natCast,ns,as']
    exact Rat.mul_le_mul_of_nonneg_left cap.2 Rat.natCast_nonneg
  have h := G.scaled
  have m : (n:Rat)*G.step=G.l*d := by rw [ns]; grind
  have t : (a:Rat)*G.step=G.l*x := by rw [as']; grind
  have r := int_power_upper a n G.step_nonneg (by omega) (by rw [m]; exact tiny)
  rw [m,t] at r
  exact r

theorem priced {x d : Rat} (a : Rat) (ok : G.accurate x) (pay : G.accurate d)
    (d0 : 0≤d) (tiny : G.l*d≤1/2) (cap : Box x d) :
    G.rise (a+x)≤G.rise a*((1+burn G.l d)+G.l*x) := by
  rw [G.shift a x ok,show 1+burn G.l d+G.l*x=1+G.l*x+burn G.l d by grind]
  exact Rat.mul_le_mul_of_nonneg_left (G.quadratic ok pay d0 tiny cap) (Rat.le_of_lt (G.rise_pos _))

end Grid
end BHPT.AtomPrep.PinSample.Meter
