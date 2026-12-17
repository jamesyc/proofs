module
public import BHPT.DirectFare

@[expose] public section

/-! The sole quadratic direct-tag correction is supported on
meeting anchors. Original degree bills already paid for these.
No atom-size cost survives in its normalized bound. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open Coins Nibble PinMerge AtomDecomposition
variable {g K v w t : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {T : AnchorTags v g} {a C : Rat} {b : SourceFare F}
    (z : Fin v) (label : (i : Fin g)→Fin (F i).order→Fin v) (vis : Active F)
    {L M : Fin g→Nat} (cost : D.Costed w v L) (base : U.Costed t v M)
    (bound : T.Bounded C) (under : Scaffold.Under b (U.tariff []) a) (a0 : 0≤a)

include bound in
theorem direct_deviation (y : Fin v) : Box (T.direct y z-1) C := by
  have h := bound.direct y z
  have u := bound.one
  constructor <;> grind

include bound under in
theorem base_under (i : Fin g) (x : Fin (F i).order) :
    Box (baseFare T z b i x) ((U.tariff [] i x:Rat)*(a*C*C)) := by
  have l := bound.base z
  have r := bound.slot i z
  have m := under i x
  have h := (Box.mul (a:=T.base z) (A:=C) (b:=T.slot i z) (B:=C)
      ⟨by grind,l.2⟩ ⟨by grind,r.2⟩).mul
      (show Box (b i x) (a*(U.tariff [] i x:Rat)) from ⟨by grind,m.2⟩)
  rw [show C*C*(a*(U.tariff [] i x:Rat))=(U.tariff [] i x:Rat)*(a*C*C) by grind] at h
  exact h

include bound in
theorem gate_box (u : Bool) (y : Fin v) : Box (gate T z u y-1) C := by
  unfold gate
  split
  · exact direct_deviation z bound y
  have := bound.one
  constructor <;> grind

include bound in
theorem cross_box {β : Type} (Y : List β) (u : β→Bool) (f : β→Fin v) :
    Box (crossTerm (Y.map (fun p => gate T z (u p) (f p)))) (C*C) := by
  have c0 := bound.one
  have p := Rat.mul_nonneg (by grind : 0≤C) (by grind : 0≤C)
  have bz : Box 0 (C*C) := ⟨by grind,p⟩
  match Y with
  | [x,y] => exact (gate_box z bound (u x) (f x)).mul (gate_box z bound (u y) (f y))
  | [] | [_] | _::_::_::_ => exact bz

include bound under base a0 in
theorem cross_unit (i : Fin g) (x : Fin (F i).order) :
    Box (crossFee D T z b label vis i x)
      (((F i).graph.degree x:Rat)*(5*(K:Rat)*(a*C^4))) := by
  have q := (cross_box z bound ((D i).direct x) (vis i) (label i)).mul (base_under z bound under i x)
  have m : U.tariff [] i x≤5*K*(F i).graph.degree x := by
    rw [tariff,fixed_here base]
    exact U.source_degree base i x
  have h := Rat.natCast_le_natCast.mpr m
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at h
  have cm := bound.one
  have p := Rat.mul_le_mul_of_nonneg_right h
      (Rat.mul_nonneg a0 (Rat.pow_nonneg (by grind : 0≤C) (n:=4)))
  unfold crossFee
  simp only [Rat.pow_succ,Rat.pow_zero] at p ⊢
  unfold Box at q
  constructor <;> grind

theorem cross_paid_only (i : Fin g) :
    ((D i).newOrder.map (crossFee D T z b label vis i)).sum=
      ((D i).meetings.map (crossFee D T z b label vis i)).sum := by
  rw [AnchorTopology.meetings,sum_filter_as_ite]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  split
  · rfl
  rename_i h
  have short : ((D i).direct x).length<2 := by
    simp only [decide_eq_true_eq,AnchorTopology.earlier,List.length_append] at h
    omega
  unfold crossFee
  cases e : (D i).direct x with
  | nil => exact Rat.zero_mul _
  | cons y ys =>
    rw [e,List.length_cons] at short
    rw [show ys=[] from List.length_eq_zero_iff.mp (by omega)]
    exact Rat.zero_mul _

include cost base bound under a0 in
theorem cross_charged (i : Fin g) :
    (16*(w:Rat))*((D i).newOrder.map (crossFee D T z b label vis i)).sum ≤
      (v:Rat)*(5*(a*C^4)) := by
  rw [cross_paid_only]
  have p := (Tariff.signed_sum (D i).meetings (F i).graph.degree _
    (5*(K:Rat)*(a*C^4)) (fun x _ => cross_unit z label vis base bound under a0 i x (D:=D))).2
  have total := cost.primary i
  rw [AnchorTopology.exceptionalCharge,AnchorTopology.exceptions,List.map_append,List.sum_append] at total
  have n : 16*w*(K*((D i).meetings.map (F i).graph.degree).sum)≤v :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))) total
  have r := Rat.natCast_le_natCast.mpr n
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at r
  have c0 := bound.one
  have t := Rat.mul_le_mul_of_nonneg_right r
    (Rat.mul_nonneg (by decide : (0:Rat)≤5) (Rat.mul_nonneg a0
      (Rat.pow_nonneg (by grind : 0≤C) (n:=4))))
  have k := Rat.mul_le_mul_of_nonneg_left p
    (Rat.mul_nonneg (by decide : (0:Rat)≤16) (Rat.natCast_nonneg (a:=w)))
  grind

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
