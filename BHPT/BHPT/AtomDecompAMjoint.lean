module
public import BHPT.AtomDecompAMprice

@[expose] public section

/-! Root-edge law and interior laws of the marked job. The price
of an internal edge ending in a marked leaf is the *actual parent
price* times 1/v, including conditionally at each source label. -/
namespace BHPT.AtomPrep.SpurChain
open Coins Binary Nibble BulkPattern
variable {v g : Nat} {p : Rat} {S : AtomTemplate v g} {E : EdgeLaw v}
    {R : RootedBulk S} (U : SpurChain R) (B : TrialBounds E p)

theorem single_price (x : Fin S.free) (y u : Fin v) :
    price (U.atAnchor B u) (single S.free x.val y) =
      if U.marked x.val then (v:Rat)⁻¹ else price (R.atAnchor B u) (single S.free x.val y) :=
  Spur.one_price B.order_pos (U.safe B u) _ _ _ x.isLt
    (R.atAnchor_size B (Nat.zero_lt_of_lt x.isLt) u).symm

theorem first_kernel (a : 0<S.fixed) (i : Nat) (first : i+1=S.free) (y u : Fin v) :
    price (U.atAnchor B u) (single S.free i y)=E.forward u y := by
  have q := U.single_price B ⟨i,by omega⟩ y u
  rw [ite_eq_right (show ¬U.marked i=true by rw [U.primary a i first];decide)] at q
  exact q.trans (R.first_kernel B a i first y u)

theorem source_pair (a : 0<S.fixed) (i : Nat) (first : i+1=S.free) (y u : Fin v) :
    E.onHost u * price (U.atAnchor B u) (single S.free i y)=
      E.joint (u,y)/((v:Rat)*(v:Rat)) := by
  rw [U.first_kernel B a i first,forward_pair_probability]

theorem clear_parent (t : LocalEdge S) (m : t∈S.graph.edges) (h : t.high.val<S.free) :
    U.marked t.high.val=false := by
  have o := R.inside_index m h
  rw [R.internal t m h]
  exact U.parents _ o.1

theorem pair_price (t : LocalEdge S) (m : t∈S.graph.edges) (h : t.high.val<S.free)
    (y z u : Fin v) :
    price (U.atAnchor B u) (double S.free t.low.val t.high.val y z)=
      if U.marked t.low.val then
        (v:Rat)⁻¹*price (R.atAnchor B u) (single S.free t.high.val z)
      else price (R.atAnchor B u) (double S.free t.low.val t.high.val y z) :=
  Spur.two_price B.order_pos (U.safe B u) _ _ _ _ _ t.property h
    (R.atAnchor_size B (Nat.zero_lt_of_lt h) u).symm (U.clear_parent t m h)

theorem fresh_joint (t : LocalEdge S) (m : t∈S.graph.edges) (h : t.high.val<S.free)
    (marked : U.marked t.low.val=true) (y z u : Fin v) :
    price (U.atAnchor B u) (double S.free t.low.val t.high.val y z)=
      (v:Rat)⁻¹*price (U.atAnchor B u) (single S.free t.high.val z) := by
  rw [U.pair_price B t m h,ite_eq_left marked]
  have e := U.single_price B ⟨t.high.val,h⟩ z u
  rw [ite_eq_right (show ¬U.marked t.high.val=true by rw [U.clear_parent t m h];decide)] at e
  exact congrArg ((v:Rat)⁻¹*·) e.symm

end BHPT.AtomPrep.SpurChain
