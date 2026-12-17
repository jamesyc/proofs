module
public import BHPT.AtomDecompAHscalar

@[expose] public section

/-! The filled law: lower and upper pointwise profiles on **both**
sides, and a joint ceiling sufficient for both directions of
conditional sampling. -/
namespace BHPT.AtomPrep
open Coins Nibble Binary PinMerge
variable {v : Nat}

theorem SignedJointLaw.fill_bad_column (Q : SignedJointLaw v)
    (good : Fin v→Bool) (v0 : 0<v) (y : Fin v) (bad : good y=false) :
    Q.fillCol good y=1 := by
  have eq : (fun x => Q.fill good x y)=fun _ => 1 := by
    funext x
    simp [SignedJointLaw.fill,bad]
  rw [SignedJointLaw.fillCol,eq,anchorSum,rat_sum_const,List.length_finRange,
    Rat.mul_one,Rat.div_def,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))]

structure EdgeLaw.Envelope (J : EdgeLaw v) (κ M : Rat) : Prop where
  left : ∀ y,κ≤J.first y ∧ J.first y≤2-κ
  right : ∀ y,κ≤J.second y ∧ J.second y≤2-κ
  joint : ∀ x y,J.joint (x,y)≤2*M

theorem SignedJointLaw.filled_envelope (Q : SignedJointLaw v)
    (good : Fin v→Bool) (v0 : 0<v) {b M κ : Rat}
    (b0 : 0<b) (b1 : b≤1) (m0 : 0≤M) (k0 : 0<κ)
    (bounds : ∀ x y,b≤Q.fill good x y ∧ Q.fill good x y≤M)
    (raw : ∀ x y,Box (Q.joint (x,y)) M)
    (range : ∀ y,good y=true→b≤Q.first y ∧ Q.first y≤2-b ∧
      b≤Q.second y ∧ Q.second y≤2-b)
    (gap : κ+5*SignedJointLaw.fillError good M≤b) :
    (Q.filledLaw good v0 b M b0 bounds).Envelope κ M := by
  let e := SignedJointLaw.fillError good M
  have e0 : 0≤e := SignedJointLaw.fill_error_nonneg m0
  have f := Q.filled_mean_error good M m0 v0 raw
  constructor
  · intro y
    apply PinFill.normalized k0 b1 e0 gap f (x:=Q.fillRow good y)
    cases h : good y
    · rw [Q.fill_bad_row good v0 y h]
      grind
    exact PinFill.range_of_box ⟨(range y h).1,(range y h).2.1⟩
      (Q.filled_omit_row good M m0 v0 raw y h)
  · intro y
    apply PinFill.normalized k0 b1 e0 gap f (x:=Q.fillCol good y)
    cases h : good y
    · rw [Q.fill_bad_column good v0 y h]
      grind
    exact PinFill.range_of_box (range y h).2.2
      (Q.filled_omit_col good M m0 v0 raw y h)
  exact fun x y => PinFill.entry k0 b1 gap f m0 (bounds x y).2

end BHPT.AtomPrep
