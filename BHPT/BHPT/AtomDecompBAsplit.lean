module
public import BHPT.AtomDecompAZprofile

@[expose] public section

/-! Separate the two chronological exposures of a terminal-parent
test. The reference may use a different gate from the realized
test. Conditioning on the bulk embedding is never required. -/
namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Binary Coins Nibble PinMerge TerminalMoments PinColor
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    (I : D.Installed v) {Z : List (Fin v)} {r : Nat}
    (O : ActualHubAllocation A.hub (A.actualPinPool Z r))
    (W : PaidOrdinaryAtoms (R.table I.label I.slotOK I.edgeOK))
    {a p b e δ : Rat}

structure TwoReads (J : TipBook R A n) (I : D.Installed v)
    (O : ActualHubAllocation A.hub (A.actualPinPool Z r))
    (W : PaidOrdinaryAtoms (R.table I.label I.slotOK I.edgeOK))
    (q f : D.LeafID→Fin v→Rat) (e : Rat) : Prop where
  pin : Box (J.route.pinned O q-J.pinGoal f) (e*(v:Rat))
  free : Box (J.route.matched R I W q-J.atomGoal f) (e*(v:Rat))

theorem TwoReads.combine {I : D.Installed v}
    {O : ActualHubAllocation A.hub (A.actualPinPool Z r)}
    {W : PaidOrdinaryAtoms (R.table I.label I.slotOK I.edgeOK)}
    {q f : D.LeafID→Fin v→Rat} (h : J.TwoReads I O W q f e)
    (agree : ∀ i,∀ x∈(U i).old,I.label i x=A.oldLabel O i x) :
    Box (Routing.tally q (I.ledger (R.pay W))-J.goal f) (2*e*(v:Rat)) := by
  rw [J.route.transfer R I O W q J.same agree,J.estimates]
  have s := h.pin.add h.free
  rw [show J.route.pinned O q-J.pinGoal f+(J.route.matched R I W q-J.atomGoal f)=
      J.route.pinned O q+J.route.matched R I W q-(J.pinGoal f+J.atomGoal f) by grind,
    show e*(v:Rat)+e*(v:Rat)=2*e*(v:Rat) by grind] at s
  exact s

theorem debit {u x y h j : Rat} (loss : Box (u-x) h)
    (main : Box (x-y) j) (b : h+j≤δ) : Box (u-y) δ := by
  have r := (loss.add main).enlarge b
  rwa [show u-x+(x-y)=u-y by grind] at r

namespace Tape

noncomputable def dTask (a : Rat) (M : Fin g×Fin v→Bool) (y z : Fin v) :=
  column (D:=D) y (fun u => (T.rows a).weight u y z) (permitted M z)

noncomputable def dMean (a : Rat) (y z : Fin v) :=
  column (D:=D) y (fun u => (T.rows a).weight u y z) (fun i => TipPlan.gate T.colors i z)

noncomputable def sTask (a : Rat) (G : Graph v) (i : Fin g) (z : Fin v) :=
  lane (D:=D) i (fun u y => (T.rows a).weight u y z) (adjacent G z)

noncomputable def sMean (a : Rat) (i : Fin g) (z : Fin v) :=
  lane (D:=D) i (fun u y => (T.rows a).weight u y z)
    (fun y => TipPlan.density T.colors (y,z))

theorem dCap (a0 : 0<a) (small : a≤C.leaf) (M y z) (u x) :
    Box (T.dTask a M y z u x) 1 :=
  column_box y z _ M (fun t => T.boxed a0 small t y z) u x

theorem sCap (a0 : 0<a) (small : a≤C.leaf) (G i z) (u x) :
    Box (T.sTask a G i z u x) 1 :=
  lane_box i _ G z (fun t y => T.boxed a0 small t y z) u x

end Tape
end BHPT.AtomPrep.AtomDecomposition.TipBook
