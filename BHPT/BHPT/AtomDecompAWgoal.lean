module
public import BHPT.AtomDecompAWcolor

@[expose] public section

/-! The constructive ideal terminal interface on the actual request
list and the matching deterministic bridge for its prelisted tests.
These statements do not assume regularity of a paid-label sample. -/
namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Binary Coins Nibble TerminalMoments PinMerge PinColor
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    (I : D.Installed v) (W : PaidOrdinaryAtoms I.templates) (far : Directed v→Bool)

noncomputable def density := J.plan.posted (I.ledger W) T.colors far

theorem ideal {a : Rat} (a0 : 0<a) (small : a≤C.leaf) :
    IdealTerminalLaw (Leaf.requests (I.layout.frame W))
      (T.density I W far) (J.plan.leaf (I.ledger W))
      (TipPlan.floor a C.δ C.κ J.M) (C.κ/20) := by
  rw [←I.queue W]
  exact J.plan.ideal (I.ledger W) T.colors far rfl J.valid J.b0 J.b1 J.m1 T.balanced
    J.order T.nonempty T.amount a0 small T.rem T.mass_exact

theorem observed (M ε : Rat) (G : Graph v) (allow : Fin g×Fin v→Bool)
    (estimate : ∀ t∈iAddresses D.idList.length v g,Box
      ((J.plan.pre T.colors far).observedTest M (I.ledger W) G allow t-
        (J.plan.pre T.colors far).idealTest M t) (ε*(v:Rat))) :
    TerminalITable G (Leaf.requests (I.layout.frame W)) allow
      (T.density I W far) M ε := by
  rw [←I.queue W]
  exact J.plan.frozen_table (I.ledger W) T.colors far rfl M ε G allow estimate

theorem at_paid (u : D.LeafID) :
    (T.density I W far).parent ((I.ledger W).request u)=J.measure (J.route.owner u) :=
  (J.plan.fetch (I.ledger W) T.colors far u).2.trans (J.stem_profile u)

theorem edge_paid (u : D.LeafID) :
    (T.density I W far).joint ((I.ledger W).request u)=(J.tipLaw u).joint :=
  (J.plan.fetch (I.ledger W) T.colors far u).1

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
