module
public import BHPT.AtomDecompUgrid

@[expose] public section

/-! A threshold exactly in the dyadic calibration used for the
other simultaneous tests, even for signed rational columns. -/
namespace BHPT.AtomPrep.PinSample.Meter
open Coins Nibble Martingale RatBounds
variable {α : Type}

theorem raise {x y : Rat} (x0 : 0≤x) (h : x≤y) (n : Nat) : x^n≤y^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih x0)
      (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (Rat.le_trans x0 h)))

theorem Grid.rise_order (G : Grid) {x : Rat} (h : G.accurate x) (n : Nat) :
    G.rise ((n:Rat)*x)=(G.rise x)^n := by
  induction n with
  | zero => simp [G.zero]
  | succ n ih =>
    rw [Rat.natCast_add,Rat.add_mul,show ((1:Nat):Rat)=1 by rfl,Rat.one_mul,
      G.shift _ _ h,ih,Rat.pow_succ]

theorem Grid.growth (G : Grid) {x : Rat} (h : G.accurate x) (x0 : 0≤x) :
    1+G.l*x≤G.rise x := by
  let n := (cut G.k x).toNat
  have a : (n:Rat)=(G.k:Rat)*x := G.nat_scale h x0
  have eq : cut G.k x=(n:Int) := by
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_natCast,a]
    exact h
  have t := G.scaled
  have e : (n:Rat)*G.step=G.l*x := by rw [a]; grind
  rw [rise,eq,Rat.zpow_natCast,←e]
  exact power_lower n G.step_nonneg

theorem Grid.threshold (G : Grid) (q : TailScale) (le : G.l=q.scale)
    (h : G.accurate (q.error/(q.order:Rat))) : q.cost≤G.rise q.error := by
  have p : 0<(q.order:Rat) := Rat.natCast_pos.mpr q.order0
  have e := Rat.mul_nonneg q.error0 (Rat.le_of_lt (Rat.inv_pos.mpr p))
  have a : 0≤q.error/(q.order:Rat) := e
  have b := Rat.mul_nonneg G.l0 a
  have u := raise (by grind : 0≤1+G.l*(q.error/(q.order:Rat))) (G.growth h a) q.order
  have back : (q.order:Rat)*(q.error/(q.order:Rat))=q.error := by
    rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt p)]
  rw [←G.rise_order h,back,le] at u
  exact u

theorem Grid.indicator_bound (G : Grid) (q : TailScale) (le : G.l=q.scale)
    (h : G.accurate (q.error/(q.order:Rat))) (x : Rat) :
    q.cost*indicator (decide (q.error≤x)) ≤ G.rise x := by
  by_cases k : q.error≤x
  · simpa [indicator,k] using Rat.le_trans (G.threshold q le h) (G.mono k)
  · simpa [indicator,k] using Rat.le_of_lt (G.rise_pos x)

def avg (A : List α) (f : α→Rat) := (A.length:Rat)⁻¹*(A.map f).sum

theorem avg_order (A : List α) (f g : α→Rat) (h : ∀ x∈A,f x≤g x) :
    avg A f≤avg A g := by
  by_cases m : A=[]
  · subst A; exact Rat.le_refl
  · exact Rat.mul_le_mul_of_nonneg_left (rat_sum_map_le A f g h)
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (List.length_pos_iff.mpr m))))

theorem avg_const (A : List α) (live : A≠[]) (c : Rat) : avg A (fun _ => c)=c := by
  have p : 0<(A.length:Rat) := Rat.natCast_pos.mpr (List.length_pos_iff.mpr live)
  rw [avg,rat_sum_const,←Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt p),Rat.one_mul]

theorem avg_add (A : List α) (f g : α→Rat) :
    avg A (fun x => f x+g x)=avg A f+avg A g := by
  rw [avg,rat_sum_map_add,Rat.mul_add]
  rfl

theorem avg_factor (A : List α) (f : α→Rat) (c : Rat) :
    avg A (fun x => c*f x)=c*avg A f := by
  rw [avg,rat_sum_map_scale,avg]
  grind

theorem avg_sub (A : List α) (f g : α→Rat) :
    avg A (fun x => f x-g x)=avg A f-avg A g := by
  unfold avg
  rw [rat_sum_map_sub]
  grind

theorem avg_close {A : List α} {f : α→Rat} {d} (h : ∀ x∈A,∀ y∈A,Close (f x) (f y) d)
    {x : α} (m : x∈A) : Box (f x-avg A f) d := by
  have live := List.ne_nil_of_mem m
  have a := avg_order A (fun _ => f x) (fun y => f y+d) (fun y n => (h x m y n).1)
  have b := avg_order A f (fun _ => f x+d) (fun y n => (h x m y n).2)
  rw [avg_const _ live,avg_add,avg_const _ live] at a
  rw [avg_const _ live] at b
  constructor <;> grind

end BHPT.AtomPrep.PinSample.Meter
