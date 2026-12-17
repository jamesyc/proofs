module
public import BHPT.AtomCandidate

@[expose] public section

/-! Descending reveal order on a genuine ordinary template. The
primary index is only interpreted when a boundary exists. -/
namespace BHPT.AtomPrep
variable {v g : Nat}

structure RootedBulk (S : AtomTemplate v g) where
  parent : Nat→Nat
  order : ∀ x, x+1<S.free → x<parent x ∧ parent x<S.free
  internal : ∀ e∈S.graph.edges, e.high.val<S.free → e.high.val=parent e.low.val
  parentEdge : ∀ x, x+1<S.free →
    ∃ e∈S.graph.edges, e.low.val=x ∧ e.high.val=parent x
  primary : Nat
  index : 0<S.fixed → primary<S.fixed
  root : ∀ e∈S.graph.edges, e.high.val=S.free+primary → e.low.val+1=S.free
  attachment : ∀ i : Fin S.fixed, ∃ e∈S.graph.edges, e.high.val=S.free+i.val ∧
    ∀ f∈S.graph.edges, f.high.val=S.free+i.val → f=e

end BHPT.AtomPrep
