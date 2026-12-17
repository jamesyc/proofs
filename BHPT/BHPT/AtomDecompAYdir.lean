module
public import BHPT.AtomDecompAXnative
public import BHPT.TerminalIToPacking

@[expose] public section

/-! Viewed as signed parent observables, (I) direction and the
first (J) row are the same test with different static coefficients.
The sparse gate is the observed one; only its reference weight
uses the ideal permission. -/
namespace BHPT.AtomPrep.AtomDecomposition
open Binary Coins Nibble PinMerge TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v}

def column (y : Fin v) (f : D.LeafID→Rat) (b : Fin g→Rat)
    (u : D.LeafID) (z : Fin v) :=
  if z=y then b (D.treeOf u)*f u else 0

theorem column_other (y : Fin v) (f : D.LeafID→Rat) (b : Fin g→Rat)
    (u : D.LeafID) (z : Fin v) (h : z≠y) :
    column (D:=D) y f b u z=0 := ite_eq_right h

def permitted (allow : Fin g×Fin v→Bool) (x : Fin v) (i : Fin g) : Rat :=
  if allow (i,x) then 1 else 0

theorem column_box (y z : Fin v) (f : D.LeafID→Rat)
    (allow : Fin g×Fin v→Bool) (bound : ∀ u,Box (f u) 1)
    (u : D.LeafID) (t : Fin v) :
    Box (column (D:=D) y f (permitted allow z) u t) 1 := by
  have h := bound u
  unfold column permitted
  split
  · split
    · rwa [Rat.one_mul]
    · rw [Rat.zero_mul];unfold Box;decide
  · unfold Box;decide

theorem column_identity (P : TerminalRoster D.idList.length v g)
    (same : P.guest=D.treeOf) (y z : Fin v) (allow : Fin g×Fin v→Bool)
    (f : D.LeafID→Rat) :
    Routing.tally (D:=D) (column (D:=D) y f (permitted allow z)) P=
      ((P.directionIndex allow y z).map f).sum := by
  rw [Routing.tally,TerminalRoster.directionIndex,sum_filter_as_ite]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  by_cases e : P.image u=y
  · cases m : allow (D.treeOf u,z) <;> simp [column,permitted,same,e,m]
  · simp [column,e]

theorem column_is_J (P : TerminalRoster D.idList.length v g)
    (same : P.guest=D.treeOf) (t : EdgeTag v) (allow : Fin g×Fin v→Bool) :
    Routing.tally (D:=D) (column (D:=D) t.arc.1 (fun _ => 1)
      (permitted allow t.arc.2)) P=((guestsAt P.queue allow t).length:Rat) := by
  rw [column_identity P same]
  have h := direction_reindex P allow t (fun _ => 1)
  unfold directionTest at h
  rw [←h,rat_sum_const,Rat.mul_one]

theorem one_point_test {d : Nat} (μ : Fin d→Rat) (y : Fin d) (t : Rat) :
    TipBook.testMean μ (fun z => if z=y then t else 0)=μ y*t/(d:Rat) := by
  let p := fun z => decide (z=y)
  have e : ((List.finRange d).filter p).Perm [y] := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr
    intro z
    simp [p]
  have q := rat_sum_perm e (fun z => μ z*t/(d:Rat))
  rw [sum_filter_as_ite,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero] at q
  rw [TipBook.testMean,←q]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  by_cases h : z=y <;> simp [p,h,Rat.div_def]

namespace TipBook
variable (J : TipBook R A n)

theorem column_goal (y : Fin v) (f : D.LeafID→Rat) (b : Fin g→Rat) :
    J.goal (column (D:=D) y f b)=((List.finRange D.idList.length).map
      fun u => (J.plan.law u).first y*b (D.treeOf u)*f u/(v:Rat)).sum := by
  rw [goal]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  unfold column
  rw [one_point_test,Rat.mul_assoc]

theorem ideal_direction {B : NativeBank v g} {C : SColorScale} (T : Tape J B C)
    (far : Directed v→Bool) (M : Rat) (y z : Fin v) :
    let L := J.plan.pre T.colors far
    J.goal (column (D:=D) y (fun u => (L.coeffs M).weight u y z)
      (fun i => L.mask i z))=L.dirIdeal M y z :=
  J.column_goal _ _ _

end TipBook
end BHPT.AtomPrep.AtomDecomposition
