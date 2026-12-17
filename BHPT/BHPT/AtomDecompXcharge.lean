module
public import BHPT.AtomDecompXshare

@[expose] public section

/-! A signed loss can be posted to the true original source of
its witness. All symbols below are deterministic after fixing the
labels, so no independence of the postselected signs is used. -/
namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open Nibble Coins
variable {g K w N v : Nat} {F : Family g} {D : AtomDecomposition F K}
    {L : Fin g→Nat} (R : D.Expansion)
    (label : (i : Fin g)→Fin (F i).order→Fin v)
    (s : Fin g→Fin v→Bool) (e : Edge v→Bool)

abbrev Values := (a : Fin D.jobs.length)→Fin (R.table label s e a).free→Rat
abbrev CheckAt := (a : Fin D.jobs.length)→Fin (R.table label s e a).free→Fin v→Bool
abbrev Events := (a : Fin D.jobs.length)→Fin (R.table label s e a).free→Bool

def Limited (f : R.Values label s e) (C : Rat) :=
  ∀ a x,Box (f a x) (((R.table label s e a).siteWeight x:Rat)*C)

noncomputable def contact (i) (u : Face) (p : List Hop) (a) :=
  (R.roster i u p a).map (label i)

noncomputable def affected (i : Fin g) (u : Face) (p : List Hop) (m : R.CheckAt label s e) :
    R.Events label s e := fun a x => (R.contact label i u p a).any (m a x)

noncomputable def shareAt (i) (u : Face) (p : List Hop) (m : R.CheckAt label s e)
    (f : R.Values label s e) : R.SiteArray label s e i :=
  fun a x _ y => Tariff.part (R.contact label i u p a) (m a x) (f a x) y

noncomputable def entry (i) (u : Face) (p : List Hop) (m : R.CheckAt label s e)
    (f : R.Values label s e) :=
  ((D i).anchors.map fun z => R.sitePost label s e i u p
    (R.shareAt label s e i u p m f) z (label i z)).sum

noncomputable def erased (i) (lost : R.Events label s e) (f : R.Values label s e) :=
  ((D.atGuest i).map fun a =>
    (R.table label s e a).siteSum (fun x => if lost a x then f a x else 0)).sum

theorem share_priced (i u p) (m : R.CheckAt label s e) {f C}
    (h : R.Limited label s e f C) :
    R.Priced label s e i u p (R.shareAt label s e i u p m f) C :=
  fun a _ _ _ x _ => Tariff.part_box _ _ (h a x) _

theorem entry_exact (B : D.Costed w N L) (i u p) (m : R.CheckAt label s e)
    (f : R.Values label s e) :
    R.entry label s e i u p m f=R.erased label s e i (R.affected label s e i u p m) f := by
  rw [entry,R.sitePost_actual label s e B,erased]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [rat_sum_map_swap,AtomTemplate.siteSum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  have t := Tariff.part_exact (R.contact label i u p a) (m a x) (f a x)
  rw [contact,List.map_map] at t
  exact t

end BHPT.AtomPrep.AtomDecomposition.Expansion
