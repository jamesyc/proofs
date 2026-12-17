module
public import BHPT.AtomDecompXnative

@[expose] public section

/-! Only host witnesses incur cost. There is no assertion that
the choice of witnesses is predictable. These deterministic sparse
bounds use the measured original uncut bills. -/
namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open Nibble
variable {g K w N v : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {L : Fin g→Nat} (R : D.Expansion)
    (label : (i : Fin g)→Fin (F i).order→Fin v)
    (s : Fin g→Fin v→Bool) (e : Edge v→Bool)
    {C : Rat} {f : R.Values label s e}

theorem clear_post (i u p) (m : R.CheckAt label s e) (f : R.Values label s e)
    (z : Fin (F i).order) (y : Fin v) (none : ∀ a x,m a x y=false) :
    R.sitePost label s e i u p (R.shareAt label s e i u p m f) z y=0 := by
  rw [sitePost,R.post_at]
  simp only [period,AtomTemplate.siteSum,shareAt,Tariff.part,none,
    Bool.false_eq_true,ite_false,Coins.rat_sum_const,Rat.mul_zero,ite_self]

theorem entry_box (B : D.Costed w N L) (H : D.Recrop U) (i u p)
    (m : R.CheckAt label s e) (c : 0≤C) (h : R.Limited label s e f C)
    (near : Fin v→Fin v→Bool) (y : Fin v)
    (focus : ∀ a x t,m a x t=true→near t y=true) :
    Box (R.entry label s e i u p m f) ((U.testAt i p (label i) near y:Rat)*C) := by
  rw [entry,H.anchors i,testAt,Tariff.filter]
  apply Tariff.signed_sum
  intro z _
  by_cases r : near (label i z) y=true
  · rw [ite_eq_left r]
    exact H.sitePost_box B R label s e i u p _ _ c
      (R.share_priced label s e i u p m h) z (label i z)
  · rw [ite_eq_right r,R.clear_post label s e i u p m f z _ (fun a x =>
      Bool.eq_false_iff.mpr (fun j => r (focus a x _ j)))]
    simp [Box]

theorem erase_box (B : D.Costed w N L) (H : D.Recrop U) (i)
    (m n : R.CheckAt label s e) (c : 0≤C) (h : R.Limited label s e f C)
    (near : Fin v→Fin v→Bool) (y : Fin v)
    (early : ∀ a x t,m a x t=true→near t y=true)
    (later : ∀ a x t,n a x t=true→near t y=true) :
    Box (R.erased label s e i (R.veto label s e m n) f)
      (((U.testAt i [.direct] (label i) near y+U.testAt i [] (label i) near y:Nat):Rat)*C) := by
  rw [R.both_entry label s e B,Rat.natCast_add,Rat.add_mul]
  exact (R.entry_box label s e B H i .primary [.direct] m c h near y early).add
    (R.entry_box label s e B H i .secondary [] n c (R.skip_limit label s e m h) near y later)

end BHPT.AtomPrep.AtomDecomposition.Expansion
