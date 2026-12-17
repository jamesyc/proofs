module
public import BHPT.SolPinSlotPaint
public import BHPT.TerminalTailCatalogue

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Coins Nibble PinMerge PinColor PinSample Binary TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    (a : Rat) (a0 : 0<a) (a1 : a≤C.leaf)
    (tag : Fin 5) (D₀ : Nat) (deg : ∀ x,(rosterIncidence A.hub x).length≤D₀)
    (nd : (A.hub.map hubKey).Nodup) (r : Nat)

local notation "H" => hubIncidence (rosterHome A.hub)
local notation "dcol" => T.directionPinPaintColumn a tag D₀ deg nd a0 a1
local notation "scol" => fun i z=>T.slotPinPaintColumn a i z tag D₀ deg nd a0 a1

noncomputable def directionPinPaintMenu : List (BulkColumn v g 5) := open Classical in
  ((FrozenOrigins.tailPairs v v).filter fun q=>decide (¬Within H (r+r) (.inl q.1) (.inl q.2))).map
    fun q=>dcol q.1 q.2

noncomputable def slotPinPaintMenu : List (BulkColumn v g 5) := open Classical in
  ((FrozenOrigins.tailPairs g v).filter fun q=>decide (¬Within H (r+r) (.inr q.1) (.inl q.2))).map
    fun q=>scol q.1 q.2

noncomputable def weightedPinPaintMenu : List (BulkColumn v g 5) :=
  T.directionPinPaintMenu a a0 a1 tag D₀ deg nd r++T.slotPinPaintMenu a a0 a1 tag D₀ deg nd r

theorem weighted_pin_paint_count :
    (T.weightedPinPaintMenu a a0 a1 tag D₀ deg nd r).length≤v*v+g*v := by
  unfold weightedPinPaintMenu directionPinPaintMenu slotPinPaintMenu
  rw [List.length_append,List.length_map,List.length_map,←FrozenOrigins.tail_pairs_length (m:=v) (v:=v),
    ←FrozenOrigins.tail_pairs_length (m:=g) (v:=v)]
  exact Nat.add_le_add (List.length_filter_le _ _) (List.length_filter_le _ _)

theorem direction_pin_paint_mem (y z : Fin v) (far : ¬Within H (r+r) (.inl y) (.inl z)) :
    dcol y z∈T.weightedPinPaintMenu a a0 a1 tag D₀ deg nd r := by
  classical
  exact List.mem_append_left _ (List.mem_map.mpr ⟨(y,z),List.mem_filter.mpr
    ⟨FrozenOrigins.tail_pair_mem y z,decide_eq_true far⟩,rfl⟩)

theorem slot_pin_paint_mem (i : Fin g) (z : Fin v) (far : ¬Within H (r+r) (.inr i) (.inl z)) :
    scol i z∈T.weightedPinPaintMenu a a0 a1 tag D₀ deg nd r := by
  classical
  exact List.mem_append_right _ (List.mem_map.mpr ⟨(i,z),List.mem_filter.mpr
    ⟨FrozenOrigins.tail_pair_mem i z,decide_eq_true far⟩,rfl⟩)

theorem weighted_pin_paint_ready (guests : g≤2*v) :
    ∀ Y∈T.weightedPinPaintMenu a a0 a1 tag D₀ deg nd r,
      Y.Calibrated (2*(D₀+1)) ∧ Y.Far (rosterHome A.hub) r ∧ Y.arity=D₀+2 := by
  classical
  intro Y mem
  rcases List.mem_append.mp mem with d|s
  · obtain ⟨⟨y,z⟩,hm,rfl⟩ := List.mem_map.mp d
    have far : ¬Within H (r+r) (.inl y) (.inl z) := of_decide_eq_true (List.mem_filter.mp hm).2
    exact ⟨T.direction_pin_paint_calibrated a tag D₀ deg nd a0 a1 y z guests,
      T.direction_pin_paint_far a tag D₀ deg nd a0 a1 y z r far,rfl⟩
  · obtain ⟨⟨i,z⟩,hm,rfl⟩ := List.mem_map.mp s
    have far : ¬Within H (r+r) (.inr i) (.inl z) := of_decide_eq_true (List.mem_filter.mp hm).2
    have c := T.slot_pin_paint_calibrated a i z tag D₀ deg nd a0 a1
    have le := Rat.natCast_le_natCast.mpr (show D₀+2≤2*(D₀+1) by omega)
    exact ⟨⟨c.1,Rat.le_trans c.2.1 le,Rat.le_trans c.2.2 le⟩,
      T.slot_pin_paint_far a i z tag D₀ deg nd a0 a1 r far,rfl⟩

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
