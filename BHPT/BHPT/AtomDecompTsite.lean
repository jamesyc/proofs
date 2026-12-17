module
public import BHPT.AtomDecompTpost

@[expose] public section

/-! Each entry is for a real local site of a real job. A coefficient
can see the host query, the destination name and the local rank. For
example it may be zero except on rooted primary attachment positions,
or only on the signed marked endpoint lists. -/
namespace BHPT.AtomPrep
open Nibble
namespace AtomTemplate
variable {v g : Nat} (S : AtomTemplate v g)

def siteSum (f : Fin S.free→Rat) := ((List.finRange _).map f).sum

theorem site_bound (f : Fin S.free→Rat) (C : Rat)
    (cap : ∀ x,Box (f x) ((S.siteWeight x:Rat)*C)) :
    Box (S.siteSum f) ((S.rowWeight:Rat)*C) :=
  Tariff.signed_sum _ _ _ _ (fun x _ => cap x)

theorem masked_site_bound (f : Fin S.free→Rat) (C : Rat) (q : Fin S.free→Bool)
    (cap : ∀ x,q x=true→Box (f x) ((S.siteWeight x:Rat)*C)) :
    Box (S.siteSum fun x => if q x then f x else 0)
      (((((List.finRange _).filter q).map S.siteWeight).sum:Rat)*C) := by
  rw [siteSum,←sum_filter_as_ite]
  exact Tariff.signed_sum _ _ _ _ (fun x h => cap x (List.mem_filter.mp h).2)

end AtomTemplate

namespace AtomDecomposition
variable {g K w N v : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {L : Fin g→Nat}
namespace Expansion
variable (R : D.Expansion) (label : (i : Fin g)→Fin (F i).order→Fin v)
    (s : Fin g→Fin v→Bool) (e : Edge v→Bool)

/-- The slot, link, mask and multiplier coordinates need not be
combined into a single index. We bind one variable host here. -/
abbrev SiteArray (i : Fin g) :=
  (a : Fin D.jobs.length)→Fin (R.table label s e a).free→Fin (F i).order→Fin v→Rat

noncomputable def period (i) (f : R.SiteArray label s e i)
    (a : Fin D.jobs.length) (z : Fin (F i).order) (y : Fin v) :=
  (R.table label s e a).siteSum (fun x => f a x z y)

noncomputable def sitePost (i) (u : Face) (p : List Hop)
    (f : R.SiteArray label s e i) (z : Fin (F i).order) (y : Fin v) :=
  R.post i u p (fun a t => R.period label s e i f a t y) z

theorem sitePost_eval (B : D.Costed w N L) (i u p) (f : R.SiteArray label s e i)
    (x : Fin (F i).order→Fin v) (q : Fin (F i).order→Bool) :
    ((D i).anchors.map fun z => if q z then R.sitePost label s e i u p f z (x z) else 0).sum =
    ((D.atGuest i).map fun a => ((R.roster i u p a).map fun z =>
      if q z then R.period label s e i f a z (x z) else 0).sum).sum := by
  let k := fun a t => R.period label s e i f a t (x t)
  rw [←R.post_mask B i u p k q]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  have d : R.sitePost label s e i u p f z (x z)=R.post i u p k z :=
    R.post_diag _ _ _ _ _ _ (fun _ _ => rfl)
  rw [d]

theorem sitePost_actual (B : D.Costed w N L) (i u p) (f : R.SiteArray label s e i) :
    ((D i).anchors.map fun z => R.sitePost label s e i u p f z (label i z)).sum =
      ((D.atGuest i).map fun a => ((R.roster i u p a).map fun z =>
        ((List.finRange (R.table label s e a).free).map fun x => f a x z (label i z)).sum).sum).sum := by
  simpa only [ite_true,period,AtomTemplate.siteSum] using
    R.sitePost_eval label s e B i u p f (label i) (fun _ => true)

def Priced (i u p) (f : R.SiteArray label s e i) (C : Rat) :=
  ∀ a∈D.atGuest i,∀ z∈R.roster i u p a,∀ x y,
    Box (f a x z y) (((R.table label s e a).siteWeight x:Rat)*C)

theorem Priced.period_bound {i u p} {f : R.SiteArray label s e i} {C : Rat}
    (cap : R.Priced label s e i u p f C) (y) :
    ∀ a∈D.atGuest i,∀ z∈R.roster i u p a,
    Box (R.period label s e i f a z y) (((R.table label s e a).rowWeight:Rat)*C) :=
  fun a m z n => (R.table label s e a).site_bound _ _ (fun x => cap a m z n x y)

end Expansion

theorem Recrop.sitePost_box (H : D.Recrop U) (B : D.Costed w N L)
    (R : D.Expansion) (label : (i : Fin g)→Fin (F i).order→Fin v)
    (s : Fin g→Fin v→Bool) (e : Edge v→Bool) (i u p)
    (f : R.SiteArray label s e i) (C : Rat) (c : 0≤C)
    (cap : R.Priced label s e i u p f C) (z y) :
    Box (R.sitePost label s e i u p f z y) ((U.fixedTest i p z:Rat)*C) :=
  H.post_one B R i u p _ (fun a => (R.table label s e a).rowWeight)
    (fun _ m => D.allowance_actual R label s e m) _ c
    (Expansion.Priced.period_bound R label s e cap y) z

theorem Recrop.sitePost_joint (H : D.Recrop U) (B : D.Costed w N L)
    (R : D.Expansion) (label : (i : Fin g)→Fin (F i).order→Fin v)
    (s : Fin g→Fin v→Bool) (e : Edge v→Bool) (i p)
    (f : Face→R.SiteArray label s e i) (C : Rat) (c : 0≤C)
    (cap : ∀ u,R.Priced label s e i u p (f u) C) (z y) :
    Box (R.sitePost label s e i .primary p (f .primary) z y+
      R.sitePost label s e i .secondary p (f .secondary) z y) ((U.fixedTest i p z:Rat)*C) :=
  H.post_pair B R i p (fun u a t => R.period label s e i (f u) a t y)
    (fun a => (R.table label s e a).rowWeight) (fun _ m => D.allowance_actual R label s e m)
    _ c (fun u => Expansion.Priced.period_bound R label s e (cap u) y) z

end AtomDecomposition
end BHPT.AtomPrep
