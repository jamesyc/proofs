module
public import BHPT.SolSlotCatalogue

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkColumn
open Coins Nibble PinColor PinSample Binary TerminalMoments
variable {v g c : Nat} (C : BulkColumn v g c) (P : BulkPaint v g c)

theorem exact_color_cost (colors : ∀ i u,u∈C.wires i→∃ q : BulkColor v g c,u=.color q.1 q.2)
    (m : Nat) (cal : C.Calibrated m) :
    C.cost P≤(C.arity:Rat)*(m:Rat) := by
  have prod (L : List (BulkWire v g c))
      (const : ∀ z∈L,∃ q : BulkColor v g c,z=.color q.1 q.2) :
      (L.map (BulkWire.allow P)).prod=1 := by
    induction L with
    | nil => rfl
    | cons z Z ih =>
      obtain ⟨q,rfl⟩ := const z List.mem_cons_self
      simp only [List.map_cons,List.prod_cons,BulkWire.allow,Rat.one_mul]
      exact ih (fun y m=>const y (List.mem_cons_of_mem _ m))
  have each (i : Fin C.count) (_ : i∈List.finRange C.count) :
      (C.coeff i).abs*((C.wires i).length:Rat)*((C.wires i).map (BulkWire.allow P)).prod≤C.cap*(C.arity:Rat) := by
    rw [prod _ (colors i),Rat.mul_one]
    have amp : (C.coeff i).abs≤C.cap := by
      have h := C.small i
      by_cases p : 0≤C.coeff i
      · rw [Rat.abs_of_nonneg p];exact h.2
      · rw [Rat.abs_of_nonpos (by grind)]
        have s := h.1
        grind
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right amp Rat.natCast_nonneg)
      (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (C.width i)) C.cap0)
  have h := rat_sum_map_le (List.finRange C.count) _ _ each
  rw [rat_sum_const,List.length_finRange] at h
  have u := Rat.mul_le_mul_of_nonneg_left cal.2.2 (Rat.natCast_nonneg (a:=C.arity))
  exact Rat.le_trans h (by grind)

end BHPT.AtomPrep.PinMerge.BulkColumn

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Coins Nibble PinColor PinMerge Binary TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    {a : Rat} (a0 : 0<a) (a1 : a≤C.leaf)
    (r : Nat) (guests : g≤2*v)

include guests in
theorem weighted_direction_report_cost (y z : Fin v)
    (far : ¬Within (hubIncidence (rosterHome A.hub)) (r+r) (.inl y) (.inl z)) :
    let Y := T.weightedDirectionColumn t scale protect a0 a1 y z
    Y.cost (T.colors.bulkPaint t scale protect)≤2*(markedSlotNormalizer C:Rat) := by
  intro Y
  have ⟨ready,_,arity⟩ := T.weighted_direction_ready t scale protect a0 a1 r guests Y
    (T.weighted_direction_mem t scale protect a0 a1 r y z far)
  have price := Y.exact_color_cost (T.colors.bulkPaint t scale protect)
    (fun i u m=>by
      unfold Y weightedDirectionColumn SignedFork.column at m
      change u∈BulkGauge.wires ((T.weightedDirectionFork t scale protect a y z).ports i) at m
      unfold BulkGauge.wires at m
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp m
      exact ⟨q,rfl⟩) _ ready
  rw [arity] at price
  exact price

theorem weighted_slot_report_cost (i : Fin g) (z : Fin v)
    (far : ¬Within (hubIncidence (rosterHome A.hub)) (r+r) (.inr i) (.inl z)) :
    let Y := T.weightedSlotColumn t scale protect a0 a1 i z
    Y.cost (T.colors.bulkPaint t scale protect)≤2*(markedSlotNormalizer C:Rat) := by
  intro Y
  have ⟨ready,_,arity⟩ := T.weighted_slot_ready t scale protect a0 a1 r Y
    (T.weighted_slot_mem t scale protect a0 a1 r i z far)
  have price := Y.exact_color_cost (T.colors.bulkPaint t scale protect)
    (fun j u m=>by
      unfold Y weightedSlotColumn SignedFork.column at m
      change u∈BulkGauge.wires ((T.weightedSlotFork t scale protect a i z).ports j) at m
      unfold BulkGauge.wires at m
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp m
      exact ⟨q,rfl⟩) _ ready
  rw [arity] at price
  exact price

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
