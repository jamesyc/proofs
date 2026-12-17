module
public import BHPT.AtomDecompAMjoint

@[expose] public section

/-! Unconditional marginals and joint probabilities after the same
source averaging as in the unmarked rooted law. -/
namespace BHPT.AtomPrep.SpurChain
open Coins Binary Nibble BulkPattern
variable {v g : Nat} {p : Rat} {S : AtomTemplate v g} {E : EdgeLaw v}
    {R : RootedBulk S} (U : SpurChain R) (B : TrialBounds E p)

theorem average_single (x : Fin S.free) (y : Fin v) :
    ((List.finRange v).map fun u =>
      E.onHost u*price (U.atAnchor B u) (single S.free x.val y)).sum =
      if U.marked x.val then (v:Rat)⁻¹ else (E.orient (R.polarity B x.val)).onHost y := by
  simp only [U.single_price B x]
  by_cases mark : U.marked x.val=true
  · simp only [ite_eq_left mark,Rat.mul_comm _ ((v:Rat)⁻¹),rat_sum_map_scale,
      marginal_normalized E B.order_pos,Rat.mul_one]
  · simp only [ite_eq_right mark]
    exact R.average_single B x y

theorem average_inner (t : LocalEdge S) (m : t∈S.graph.edges) (h : t.high.val<S.free) :
    ∃ b, ∀ y z, ((List.finRange v).map fun u => E.onHost u *
      price (U.atAnchor B u) (double S.free t.low.val t.high.val y z)).sum =
      if U.marked t.low.val then
        (v:Rat)⁻¹*(E.orient (R.polarity B t.high.val)).onHost z
      else (E.orient b).joint (z,y)/((v:Rat)*(v:Rat)) := by
  obtain ⟨b,c⟩ := R.average_inner B t m h
  refine ⟨b,fun y z => ?_⟩
  by_cases a : U.marked t.low.val=true
  · simp only [U.pair_price B t m h,ite_eq_left a]
    have swap (u : Fin v) : E.onHost u *
        ((v:Rat)⁻¹ * price (R.atAnchor B u) (single S.free t.high.val z)) =
        (v:Rat)⁻¹ * (E.onHost u * price (R.atAnchor B u) (single S.free t.high.val z)) := by grind
    simp only [swap,rat_sum_map_scale]
    exact congrArg ((v:Rat)⁻¹*·) (R.average_single B ⟨_,h⟩ z)
  simp only [U.pair_price B t m h,ite_eq_right a]
  exact c y z

end BHPT.AtomPrep.SpurChain
