module
public import BHPT.AtomBulkFinishBanked

@[expose] public section

/-! # The measured ordinary ledger with no new-source drift remaining.
Both sides include the public and old-source charges. The omission
debit is retained on the lower side, *not* in the positive upper bound.
-/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

open FamilyAnchorState FamilyAnchorState.NativeAnchorRun
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : D.Sound}
variable {A Z : NativeAnchorState D v O E} {W : List (Fin g)} {tr : Trace v}

open AtomDecomposition
variable {C err : Rat} {L : Fin g→Nat} {exp : Nat} {price : Rat}

variable {B : BulkBoard R v c}
namespace BulkDeviation

theorem settle {x f y d p q l : Rat} {positive : Prop}
    (e : BulkDeviation (x-f*(y+d)) p l positive) (h : Box (f*d) q) :
    BulkDeviation (x-f*y) (p+q) l positive := by
  have t : BulkDeviation (f*d) q 0 True := BulkDeviation.within Rat.le_refl h
  have s := e.add t
  rw [show x-f*(y+d)+f*d=x-f*y by grind,Rat.add_zero] at s
  exact s.weaken Rat.le_refl Rat.le_refl (fun b => ⟨b,trivial⟩)

end BulkDeviation

namespace BulkReport
variable (T : BulkReport B i)

noncomputable def costFor (e : Rat) (exception : Nat) : Rat :=
  (error B*((3*v:Nat):Rat)+T.surcharge*(exception:Rat))+T.fee e

theorem discharge (cost : D.Costed w v limit) (within : (F i).order≤v)
    {e : Rat} (paid : T.Banked e) (exception missed : Nat)
    (over : B.volume i T.exception ≤ exception)
    (close : B.volume i T.omitted ≤ missed) :
    BulkDeviation (T.observed-T.factor*T.goal)
      (T.costFor e exception) (T.ticket*(missed:Rat)) T.Positive :=
  (T.controlled cost within _ _ over close).settle paid

end BulkReport

namespace BulkBoard
variable (B : BulkBoard R v c) {e : Rat}

noncomputable def debit (T : BulkReport B i) (e : Rat) :=
  T.costFor e (R.exceptionCost B.label B.slots B.edges i)

theorem slot_bill (early : B.Earlier) (cost : D.Costed w v limit) (within : (F i).order≤v)
    (y : Fin v) (q : B.Field Rat) (ok : B.coefficients q)
    (paid : (B.census i y q ok).Banked e) :
    BulkDeviation ((v:Rat)*B.actual i y q-B.slotPrice i y*B.ideal i y q)
      (B.debit (B.census i y q ok) e) ((B.census i y q ok).ticket*(B.lost i y:Rat))
      (∀ a∈D.atGuest i,∀ x,0≤q a x) :=
  (B.slot_ledger early cost within y q ok).settle paid

theorem inside_bill (cost : D.Costed w v limit) (within : (F i).order≤v)
    (y z : Fin v) (paid : (B.inner i y z).Banked e) :
    (v:Rat)^2*B.directed i y z ≤
      B.edgePrice i y z*(B.inner i y z).goal + B.debit (B.inner i y z) e := by
  let T := B.inner i y z
  have h := T.discharge cost within paid _ _ (B.exceptional_arity i y z) (Nat.le_refl _)
  have a := h.upper (B.inner_positive i y z)
  rw [show T.observed=_ from B.internal_observed i y z] at a
  exact (show ∀ a b c : Rat,a-b≤c→a≤b+c by intros;grind) _ _ _ a

theorem actual_inside (cost : D.Costed w v limit) (within : (F i).order≤v)
    (y z : Fin v) (one : (B.inner i y z).Banked e) (two : (B.inner i z y).Banked e) :
    (v:Rat)^2*(B.directed i y z+B.directed i z y) ≤ B.edgePrice i y z*B.wanted i y z+
      (B.debit (B.inner i y z) e+B.debit (B.inner i z y) e) := by
  have a := B.inside_bill cost within y z one
  have b := B.inside_bill cost within z y two
  rw [B.price_symmetric] at b
  rw [Rat.mul_add,←B.internal_wanted]
  exact (show ∀ a b c d f j k : Rat,
    a≤c*d+j→b≤c*f+k→a+b≤c*(d+f)+(j+k) by intros;grind) _ _ _ _ _ _ _ a b

end BulkBoard
end BHPT.AtomPrep.PinMerge
