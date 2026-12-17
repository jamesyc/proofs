module
public import BHPT.AtomDecompTsite

@[expose] public section

/-! Postselected losses. The cap is simultaneous in every family
of signed coefficients inside the envelope. In particular the masks
and signs may be chosen after the new labels, without any conditional
concentration argument. -/
namespace BHPT.AtomPrep.AtomDecomposition
open Nibble
variable {g K w N v k limit : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {L : Fin g→Nat}

namespace Expansion
variable (R : D.Expansion) (label : (i : Fin g)→Fin (F i).order→Fin v)
    (s : Fin g→Fin v→Bool) (e : Edge v→Bool)

abbrev Observer :=
  (a : Fin D.jobs.length)→Fin (R.table label s e a).free→Fin v→Rat

def Bounded (f : R.Observer label s e) (C : Rat) :=
  ∀ a x y, Box (f a x y) (((R.table label s e a).siteWeight x:Rat)*C)

open Classical in
noncomputable def forfeited (f : R.Observer label s e)
    (near : Fin v→Fin v→Bool) (i : Fin g) (y : Fin v) :=
  ((D.atGuest i).map fun a => if R.lost i (label i) near y a
    then (R.table label s e a).siteSum (fun x => f a x y) else 0).sum

theorem forfeit_cost {f C} (cap : R.Bounded label s e f C)
    (near : Fin v→Fin v→Bool) (i : Fin g) (y : Fin v) :
    Box (R.forfeited label s e f near i y)
      ((R.lostWeight i (fun a => (R.table label s e a).rowWeight) (label i) near y:Rat)*C) := by
  classical
  rw [forfeited,lostWeight]
  apply Tariff.signed_sum
  intro a _
  by_cases q : R.lost i (label i) near y a
  · rw [ite_eq_left q,ite_eq_left q]
    exact (R.table label s e a).site_bound _ _ (fun x => cap a x y)
  · rw [ite_eq_right q,ite_eq_right q]
    simp [Box]

theorem forfeit_row (B : D.Costed w N L)
    {f C} (c : 0≤C) (cap : R.Bounded label s e f C)
    (near : Fin v→Fin v→Bool) (i : Fin g)
    (width : ∀ x, ((List.finRange v).filter (near x)).length≤k) :
    Box ((List.finRange v).map (R.forfeited label s e f near i)).sum
      (((3*(k*((F i).order+2*(F i).size)):Nat):Rat)*C) := by
  let w₀ := fun a => (R.table label s e a).rowWeight
  have total := R.total label s e B i
  exact Tariff.enlarge_sum
    (Tariff.signed_sum _ (R.lostWeight i w₀ (label i) near) _ _
      (fun y _ => R.forfeit_cost label s e cap near i y)) c
    (Nat.le_trans (R.row_loss B i w₀ (label i) near k width)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ total)))

end Expansion

theorem SmallCapture.forfeit_column {label : (i : Fin g)→Fin (F i).order→Fin v}
    (mask : U.SmallCapture k limit label) (B : D.Costed w N L) (H : D.Recrop U)
    (R : D.Expansion) (s : Fin g→Fin v→Bool) (e : Edge v→Bool)
    {f C} (c : 0≤C) (cap : R.Bounded label s e f C)
    (near : Fin v→Fin v→Bool) (y : Fin v)
    (width : ((List.finRange v).filter (fun x => near x y)).length≤k) :
    Box ((List.finRange g).map fun i => R.forfeited label s e f near i y).sum
      (((2*limit:Nat):Rat)*C) := by
  let w₀ := fun a => (R.table label s e a).rowWeight
  exact Tariff.enlarge_sum
    (Tariff.signed_sum _ (fun i => R.lostWeight i w₀ (label i) near y) _ _
      (fun i _ => R.forfeit_cost label s e cap near i y)) c
    (mask.bill_union B H R w₀ s e (fun _ => Nat.le_refl _) near y width)

end BHPT.AtomPrep.AtomDecomposition
