module
public import BHPT.AtomBulkFinishIncEnd

@[expose] public section

/-! # The two primary-anchor observables on the same job roster
An edge forecast posts its first-step transition to the original
anchor.  A host-degree forecast instead posts one.  All sums are
over actual job ownership, not over admissible ordered label pairs. -/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition
variable {v g c j K w : Nat} {S : AtomTemplate v g} {F : Family g}
    {D : AtomDecomposition F K} {R : D.Expansion} {limit : Fin g → Nat}

namespace BulkBoard
variable (B : BulkBoard R v c)

noncomputable def primaryAt (a : Fin D.jobs.length) (y : Fin v) : Prop :=
  0<(B.job a).fixed ∧ (B.cell a).root.start (B.cell a).trials.order_pos=y

noncomputable def firstFare (z y : Fin v) (a : Fin D.jobs.length) :=
  (v:Rat)*(B.cell a).source.forward z y

theorem fare_cap (z y : Fin v) (a) :
    0≤B.firstFare z y a ∧ B.firstFare z y a≤B.amp := by
  have h : (B.cell a).source.forward z y≤B.p := (B.cell a).trials.transition true z y
  exact ⟨Rat.mul_nonneg Rat.natCast_nonneg (forward_nonneg _ _ _),
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h Rat.natCast_nonneg) B.rate⟩

theorem empty_port (a) (h : ¬0<(B.job a).fixed) :
    R.port (D.job a).1 .primary a=[] := by
  have m : (D.job a).2.fixed=[] := List.eq_nil_of_length_eq_zero
    (Nat.eq_zero_of_not_pos h)
  have g : D.gates (D.job a).1 a=(D.job a).2.fixed :=
    D.gates_eq (A:=(D.job a).2) rfl
  rw [Expansion.port,g,m,List.filter_nil]

open scoped Classical in
theorem at_arm (a) (y z : Fin v) :
    ((List.finRange (B.job a).fixed).map fun j =>
      (B.cell a).arm B.status B.tape B.ground j y z).sum =
    if B.primaryAt a z then B.slotPrice (B.job a).guest y * B.firstFare z y a else 0 := by
  let S := B.job a
  let T := (B.cell a).root
  by_cases att : 0<(B.job a).fixed
  · let i := T.primaryIndex att
    let price := B.slotPrice S.guest y*B.firstFare z y a
    have main := Lens.one_site _ (List.nodup_finRange _)
      (List.mem_finRange i) (fun _ => if S.anchor i=z then price else 0)
    apply Eq.trans _ (main.trans ?_)
    · apply congrArg List.sum
      apply List.map_congr_left
      intro j _
      rw [BulkLocal.arm]
      by_cases hit : j=i
      · rw [hit,ite_eq_left rfl]
        have eq : i.val=(B.cell a).root.primary := rfl
        simp only [eq,and_true]
        rfl
      have diff : j.val≠(B.cell a).root.primary := fun e => hit (Fin.ext e)
      rw [ite_eq_right hit,ite_eq_right (fun h => diff h.2)]
    have eq : S.anchor i=z ↔ B.primaryAt a z := by
      rw [primaryAt,RootedBulk.start,dite_eq_left att]
      exact ⟨fun h => ⟨att,h⟩,And.right⟩
    exact ite_congr (propext eq) (fun _ => rfl) (fun _ => rfl)
  have empty : List.finRange (B.job a).fixed=[] := List.eq_nil_of_length_eq_zero
    ((List.length_finRange).trans (Nat.eq_zero_of_not_pos att))
  rw [empty,List.map_nil,List.sum_nil,ite_eq_right (fun h => att h.1)]

noncomputable def priceAt (R : D.Expansion) (q : Fin D.jobs.length→Rat) (i : Fin g) :=
  R.post i .primary [] (fun a _ => q a)

noncomputable def atSource (W : Fin g→Rat) (q : Fin D.jobs.length→Rat) (z : Fin v) :=
  ((List.finRange g).map fun i => W i*
    ((D i).anchors.map fun p => if B.label i p=z then priceAt R q i p else 0).sum).sum

end BulkBoard
end BHPT.AtomPrep.PinMerge
