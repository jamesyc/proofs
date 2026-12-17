module
public import BHPT.AtomDecompTprice

@[expose] public section

/-! Weighted room for an actual precursor. Ticket signs may be
different on the two ports, including when they are both routed
to the same older name. Their joint envelope is still ONE original
uncropped test, not two capped copies. -/
namespace BHPT.AtomPrep.AtomDecomposition
open Nibble
variable {g K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {L : Fin g→Nat}
namespace Expansion
variable (R : D.Expansion)

noncomputable def post (i) (u : Face) (p : List Hop)
    (f : Fin D.jobs.length→Fin (F i).order→Rat) :=
  Tariff.signed (D.atGuest i) (R.roster i u p) f

theorem post_at (i u p f z) :
    R.post i u p f z = ((D.atGuest i).map fun a =>
      ((R.roster i u p a).map fun t => if decide (z=t) then f a t else 0).sum).sum :=
  Tariff.signed_at ..

theorem post_mask (B : D.Costed w N L) (i u p f) (q : Fin (F i).order→Bool) :
    ((D i).anchors.map fun z => if q z then R.post i u p f z else 0).sum =
      ((D.atGuest i).map fun a => ((R.roster i u p a).map
        fun z => if q z then f a z else 0).sum).sum :=
  Tariff.signed_receipt _ (B.anchors i) _ _ _ (fun a _ => R.roster_subset B i u p a) q

theorem post_sum (B : D.Costed w N L) (i u p f) :
    ((D i).anchors.map (R.post i u p f)).sum =
      ((D.atGuest i).map fun a => ((R.roster i u p a).map (f a)).sum).sum := by
  simpa only [ite_true] using R.post_mask B i u p f (fun _ => true)

theorem post_diag (i u p) (f k : Fin D.jobs.length→Fin (F i).order→Rat) (z) (same : ∀ a∈D.atGuest i,f a z=k a z) :
    R.post i u p f z=R.post i u p k z :=
  Tariff.signed_diag _ _ _ _ _ same

theorem post_box (i u p) (f : Fin D.jobs.length→Fin (F i).order→Rat) (wage : Fin D.jobs.length→Nat) (C : Rat)
    (small : ∀ a∈D.atGuest i,∀ z∈R.roster i u p a,Box (f a z) ((wage a:Rat)*C)) (z) :
    Box (R.post i u p f z) ((R.due i u p wage z:Rat)*C) :=
  Tariff.signed_box _ _ _ _ _ small z

end Expansion

theorem Recrop.post_pair (H : D.Recrop U) (B : D.Costed w N L)
    (R : D.Expansion) (i p) (f : Face→Fin D.jobs.length→Fin (F i).order→Rat)
    (wage : Fin D.jobs.length→Nat) (small : ∀ a∈D.atGuest i,wage a≤D.allowance i a)
    (C : Rat) (c : 0≤C)
    (price : ∀ u,∀ a∈D.atGuest i,∀ z∈R.roster i u p a,Box (f u a z) ((wage a:Rat)*C)) (z) :
    Box (R.post i .primary p (f .primary) z+R.post i .secondary p (f .secondary) z)
      ((U.fixedTest i p z:Rat)*C) := by
  have a := (R.post_box i .primary p _ wage C (price .primary) z).add
    (R.post_box i .secondary p _ wage C (price .secondary) z)
  rw [←Rat.add_mul,←Rat.natCast_add] at a
  exact Tariff.enlarge_sum a c (H.joint B R i p wage small z)

theorem Recrop.post_one (H : D.Recrop U) (B : D.Costed w N L)
    (R : D.Expansion) (i u p) (f : Fin D.jobs.length→Fin (F i).order→Rat)
    (wage : Fin D.jobs.length→Nat) (small : ∀ a∈D.atGuest i,wage a≤D.allowance i a)
    (C : Rat) (c : 0≤C)
    (price : ∀ a∈D.atGuest i,∀ z∈R.roster i u p a,Box (f a z) ((wage a:Rat)*C)) (z) :
    Box (R.post i u p f z) ((U.fixedTest i p z:Rat)*C) :=
  Tariff.enlarge_sum (R.post_box i u p f wage C price z) c (H.single B R i u p wage small z)

end BHPT.AtomPrep.AtomDecomposition
