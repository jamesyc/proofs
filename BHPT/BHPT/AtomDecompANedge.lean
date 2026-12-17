module
public import BHPT.AtomDecompANbound

@[expose] public section

/-! The first and second uncut prices agree exactly with the
corresponding unmarked or lower-rank entry. The statements allow
zero anchors and a bare one-point uniform job. -/
namespace BHPT.AtomPrep.SpurChain
open Coins Binary Nibble BulkPattern PinMerge
variable {v g : Nat} {p : Rat} {S : AtomTemplate v g} {E : EdgeLaw v}
    {R : RootedBulk S} (U : SpurChain R) (B : TrialBounds E p)

theorem blank (R : RootedBulk S) (pos : 0<S.free) :
    PinMerge.unitAverage R B (List.replicate S.free none)=1 := by
  have b (u : Fin v) : PinMerge.unitPrice R B (List.replicate S.free none) u=1 := by
    have h := Spur.free_price (R.atAnchor B u)
    rw [R.atAnchor_size B pos u] at h
    rw [PinMerge.unitPrice,Spur.pins_blank,List.length_nil,Rat.pow_zero,Rat.one_mul,h]
  simp only [PinMerge.unitAverage,b,Rat.mul_one]
  exact marginal_normalized E B.order_pos

theorem unit_single (x : Fin S.free) (y u : Fin v) :
    U.unitPrice B (single S.free x.val y) u=if U.marked x.val then 1
      else PinMerge.unitPrice R B (single S.free x.val y) u := by
  have pos := Nat.zero_lt_of_lt x.isLt
  rw [U.cost_eq B _ (single_size _ _ y x.isLt).1 pos,Spur.erase_single _ _ _ y x.isLt]
  by_cases h : U.marked x.val=true
  · have e := Spur.free_price (R.atAnchor B u)
    rw [R.atAnchor_size B pos u] at e
    rw [ite_eq_left h,ite_eq_left h,PinMerge.unitPrice,Spur.pins_blank,List.length_nil,
      Rat.pow_zero,Rat.one_mul,e]
  rw [ite_eq_right h,ite_eq_right h]

theorem unit_double (t : LocalEdge S) (m : t∈S.graph.edges) (inside : t.high.val<S.free)
    (y z u : Fin v) :
    U.unitPrice B (double S.free t.low.val t.high.val y z) u=if U.marked t.low.val then
      PinMerge.unitPrice R B (single S.free t.high.val z) u
    else PinMerge.unitPrice R B (double S.free t.low.val t.high.val y z) u := by
  rw [U.cost_eq B _ (double_size S.free t.low.val t.high.val y z t.property inside).1 (Nat.zero_lt_of_lt inside),
    Spur.erase_double U.marked S.free t.low.val t.high.val y z t.property inside (U.clear_parent t m inside)]
  by_cases h : U.marked t.low.val=true
  · rw [ite_eq_left h,ite_eq_left h]
  rw [ite_eq_right h,ite_eq_right h]

theorem unitAverage_single (x : Fin S.free) (y : Fin v) :
    U.unitAverage B (single S.free x.val y)=if U.marked x.val then 1
      else (E.orient (R.polarity B x.val)).first y := by
  have pos := Nat.zero_lt_of_lt x.isLt
  rw [U.average_eq B _ (single_size _ _ y x.isLt).1 pos,Spur.erase_single _ _ _ y x.isLt]
  by_cases h : U.marked x.val=true
  · rw [ite_eq_left h,ite_eq_left h,blank B R pos]
  rw [ite_eq_right h,ite_eq_right h]
  exact PinMerge.unitAverage_single R B x y

theorem unitAverage_pair (t : LocalEdge S) (m : t∈S.graph.edges) (inside : t.high.val<S.free) :
    ∃ b,∀ y z,U.unitAverage B (double S.free t.low.val t.high.val y z)=
      if U.marked t.low.val then (E.orient (R.polarity B t.high.val)).first z
      else (E.orient b).joint (z,y) := by
  obtain ⟨b,h⟩ := PinMerge.unitAverage_pair R B t m inside
  refine ⟨b,fun y z => ?_⟩
  rw [U.average_eq B _ (double_size S.free t.low.val t.high.val y z t.property inside).1 (Nat.zero_lt_of_lt inside),
    Spur.erase_double U.marked S.free t.low.val t.high.val y z t.property inside (U.clear_parent t m inside)]
  by_cases a : U.marked t.low.val=true
  · rw [ite_eq_left a,ite_eq_left a]
    exact PinMerge.unitAverage_single R B ⟨_,inside⟩ z
  rw [ite_eq_right a,ite_eq_right a]
  exact h y z

end BHPT.AtomPrep.SpurChain
