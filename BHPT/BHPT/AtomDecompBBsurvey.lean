module
public import BHPT.AtomDecompBAwitness
public import BHPT.AtomBulkFinishScoreRead

@[expose] public section

/-! Each signed S test is supported on one actual guest row or one
actual host column. Both the observation and reference share that
support, so neither summation pays a rectangular v-by-g budget. -/
namespace BHPT.AtomPrep.AtomDecomposition
open Binary Coins Nibble PinMerge TerminalMoments PinColor
variable {g v K n c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : TipBook.Tape J B C)
    (P : BulkBoard R v c)
    {a p b e δ η : Rat}


structure Survey (D : AtomDecomposition F K) (v : Nat) where
  axis : Stripe v g
  q : D.LeafID→Fin v→Rat
  f : D.LeafID→Fin v→Rat
  cap : ∀ u y,Box (q u y) 1
  outside : ∀ u y,(D.treeOf u,y)∉axis.sites→q u y=0 ∧ f u y=0

namespace Survey
variable (E : Survey D v)

noncomputable def direction (a0 : 0<a) (small : a≤C.leaf)
    (M : Fin g×Fin v→Bool) (y z : Fin v) : Survey D v where
  axis := .column y
  q := T.dTask a M y z
  f := T.dMean a y z
  cap := T.dCap a0 small _ _ _
  outside _u x m :=
    have d : x≠y := fun h => m ((Stripe.at_column y _).mpr h)
    ⟨column_other (D:=D) _ _ _ _ _ d,column_other (D:=D) _ _ _ _ _ d⟩

noncomputable def slot (a0 : 0<a) (small : a≤C.leaf)
    (G : Graph v) (i : Fin g) (z : Fin v) : Survey D v where
  axis := .row i
  q := T.sTask a G i z
  f := T.sMean a i z
  cap := T.sCap a0 small _ _ _
  outside u _x m :=
    have d : D.treeOf u≠i := fun h => m ((Stripe.at_row i _).mpr h)
    ⟨lane_other (D:=D) _ _ _ _ _ d,lane_other (D:=D) _ _ _ _ _ d⟩

def witness (D : AtomDecomposition F K) (M : Fin g×Fin v→Bool) (p : Rat)
    (y z : Fin v) : Survey D v where
  axis := .column y
  q := TipBook.jTask D M y z
  f := TipBook.jMean D p y
  cap := TipBook.jCap _ _ _
  outside _u x m :=
    have d : x≠y := fun h => m ((Stripe.at_column y _).mpr h)
    ⟨column_other (D:=D) _ _ _ _ _ d,column_other (D:=D) _ _ _ _ _ d⟩

variable (H : D.Routing A)

noncomputable def actual : ScoreTable P.job := H.atomPart R E.q
noncomputable def mean : ScoreTable P.job := H.atomPart R E.f

theorem off (a : Fin D.jobs.length) (x : P.Idx a) (y : Fin v)
    (out : ((P.job a).guest,y)∉E.axis.sites) :
    E.actual P H a x y=0 ∧ E.mean P H a x y=0 := by
  change H.weight E.q (sortedPayer R A a x) y=0 ∧ H.weight E.f (sortedPayer R A a x) y=0
  unfold Routing.weight Routing.sent
  split
  next h =>
    have e := H.owner_guest (Classical.choose h)
    rw [Classical.choose_spec h] at e
    exact E.outside _ _ (by rw [←e];exact out)
  exact ⟨rfl,rfl⟩

theorem active : E.axis.holds (E.actual P H) :=
  fun a x y m => Classical.byContradiction (fun bad => m (E.off P H a x y bad).1)

theorem bound (a : Fin D.jobs.length) (x : P.Idx a) (y : Fin v) :
    Box (E.actual P H a x y) 1 :=
  H.weight_box E.q (by decide) E.cap _ _

noncomputable def coeff (y : Fin v) : P.Field Rat :=
  fun a x => E.actual P H a x y

theorem adequate (y : Fin v) : P.coefficients (E.coeff P H y) := by
  intro a x
  refine (E.bound P H a x y).enlarge ?_
  have h : 1≤(P.job a).siteWeight x := Nat.le_add_right _ _
  simpa only [Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr h

noncomputable def watch := P.scoreWatch E.axis (E.actual P H)

theorem meter (sign : 1≤b) : BulkMeter P.job b (E.watch P H) :=
  score_tariff E.axis (E.actual P H) b (by grind)
    (fun a x y => (E.bound P H a x y).enlarge sign)

end Survey
end BHPT.AtomPrep.AtomDecomposition
