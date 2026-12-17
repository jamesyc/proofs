module
public import BHPT.AtomDecompPwalk

@[expose] public section

/-! Simultaneous domination of the two actual roles. A residual
job may have changed both its root and its orientation. It is not
permitted to spend a pre-crop gate twice, even across such changes. -/
namespace BHPT.AtomPrep.AtomDecomposition
open Decomp
variable {g K w N v : Nat} {F : Family g} {D U : AtomDecomposition F K} {L : Fin g→Nat}

namespace Recrop
variable (H : D.Recrop U)
include H

theorem base (B : D.Costed w N L) (R : D.Expansion)
    (i) (f : Fin D.jobs.length→Nat) (cap : ∀ a∈D.atGuest i,f a≤D.allowance i a)
    (z : Fin (F i).order) :
    R.due i .primary [] f z + R.due i .secondary [] f z ≤ U.sourceCost i z := by
  rw [R.both_ports,U.sourceFormula]
  refine Tariff.debit ((nd _).filter _) _ (fun a b => D.chamber i a⊆U.chamber i b)
    _ _ ?_ ?_ ?_
  · intro a m
    obtain ⟨n,h⟩ := List.mem_filter.mp m
    obtain ⟨b,k,s,r⟩ := H.onto_old n
    exact ⟨b,List.mem_filter.mpr ⟨k,decide_eq_true (r (of_decide_eq_true h))⟩,s⟩
  · intro a m c n b k s t
    exact B.same_gate (i:=i) (b:=b) (z:=z)
      (of_decide_eq_true (List.mem_filter.mp m).2)
      (of_decide_eq_true (List.mem_filter.mp n).2)
      (of_decide_eq_true (List.mem_filter.mp k).2) s t
  · intro a m b _ s
    exact Nat.le_trans (cap a (List.mem_filter.mp m).1)
      (D.allowance_mono U (List.mem_filter.mp m).1 s)

theorem joint (B : D.Costed w N L) (R : D.Expansion)
    (i p) (f : Fin D.jobs.length→Nat) (cap : ∀ a∈D.atGuest i,f a≤D.allowance i a)
    (z : Fin (F i).order) :
    R.due i .primary p f z + R.due i .secondary p f z ≤ U.fixedTest i p z := by
  rw [R.due_walk B i .primary p,R.due_walk B i .secondary p]
  unfold fixedTest route
  rw [Tariff.issue_add,H.anchors,H.same_walk]
  exact Tariff.issue_mono _ _ _ _ _ (fun x _ => H.base B R i f cap x)

theorem single (B : D.Costed w N L) (R : D.Expansion)
    (i u p) (f : Fin D.jobs.length→Nat) (cap : ∀ a∈D.atGuest i,f a≤D.allowance i a)
    (z : Fin (F i).order) : R.due i u p f z ≤ U.fixedTest i p z := by
  have h := H.joint B R i p f cap z
  cases u <;> omega

theorem table_joint (B : D.Costed w N L) (R : D.Expansion) (i p)
    (label : (j : Fin g)→Fin (F j).order→Fin v) (s : Fin g→Fin v→Bool) (e : Edge v→Bool)
    (f : Fin D.jobs.length→Nat) (cap : ∀ a∈D.atGuest i,f a≤(R.table label s e a).rowWeight)
    (z : Fin (F i).order) :
    R.due i .primary p f z + R.due i .secondary p f z ≤ U.fixedTest i p z :=
  H.joint B R i p f (fun a m => Nat.le_trans (cap a m) (D.allowance_actual R label s e m)) z

end Recrop

end BHPT.AtomPrep.AtomDecomposition
