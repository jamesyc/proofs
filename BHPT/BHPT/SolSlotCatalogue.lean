module
public import BHPT.SolOrdinarySlotPrice
public import BHPT.SolDirectionCatalogue

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Coins Nibble PinColor PinMerge Binary TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    {a : Rat} (a0 : 0<a) (a1 : a≤C.leaf)

local notation "paint" => T.colors.bulkPaint t scale protect
local notation "ink" => SColorScale.ink.ordinarySlot

theorem slot_actual_edge_density (sym : ∀ x y,T.colors.ideal x y=T.colors.ideal y x)
    (y z : Fin v) (ne : y≠z) :
    (paint).density (physicalPort (Edge.ofDistinct y z ne),1)=
      (C.leaf-2*C.ε)*T.colors.ideal y z := by
  rw [T.colors.exact_color_density,T.colors.physical_colors]
  change (C.leaf-2*C.ε)*T.colors.ideal (Edge.ofDistinct y z ne).low
    (Edge.ofDistinct y z ne).high=_
  unfold Edge.ofDistinct
  split
  · rfl
  · exact congrArg (fun k=>(C.leaf-2*C.ε)*k) (sym z y)

theorem slot_terminal_edge_pos (y z : Fin v) (ne : y≠z) :
    0<(paint).density (physicalPort (Edge.ofDistinct y z ne),1) := by
  rw [T.colors.exact_color_density,T.colors.physical_colors]
  change 0<(C.leaf-2*C.ε)*T.colors.ideal (Edge.ofDistinct y z ne).low
    (Edge.ofDistinct y z ne).high
  apply Rat.mul_pos C.term0
  have h := T.colors.ideal_floor (Edge.ofDistinct y z ne).low (Edge.ofDistinct y z ne).high
  have p := C.δ0
  grind

theorem slot_terminal_forecast_bias (sym : ∀ x y,T.colors.ideal x y=T.colors.ideal y x)
    (y z : Fin v) (ne : y≠z) :
    Box ((paint).density (physicalPort (Edge.ofDistinct y z ne),1)-TipPlan.density T.colors (y,z))
      (2*C.ε*C.stock⁻¹) := by
  rw [T.slot_actual_edge_density t scale protect sym y z ne]
  have lo := Rat.le_trans (Rat.le_of_lt C.δ0) (T.colors.ideal_floor y z)
  have hi := TailProbe.ideal_le_stock_inverse T.colors y z
  have ep := Rat.mul_nonneg (by decide : (0:Rat)≤2) (Rat.le_of_lt C.ε0)
  have p := Rat.mul_nonneg ep lo
  have b := Rat.mul_le_mul_of_nonneg_left hi ep
  have e := Rat.mul_nonneg ep (Rat.le_of_lt (Rat.inv_pos.mpr (SColorTargets.stock_pos (C:=C))))
  change Box ((C.leaf-2*C.ε)*T.colors.ideal y z-C.leaf*T.colors.ideal y z) _
  exact ⟨by grind,by grind⟩

private theorem norm_pos : 0<C.κ/20 :=
  Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))

include J in
private theorem slot_cap_nonneg : 0≤(2*(C.κ/20)⁻¹)*(v:Rat)⁻¹ :=
  Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (norm_pos (C:=C)))))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr J.v0)))

noncomputable def weightedSlotFork (a : Rat) (i : Fin g) (z : Fin v) :=
  J.ordinarySlotFork paint ink 1 i z (fun u y=>(T.rows a).weight u y z)

noncomputable def weightedSlotColumn (i : Fin g) (z : Fin v) : BulkColumn v g 5 :=
  (T.weightedSlotFork t scale protect a i z).column paint
    ((2*(C.κ/20)⁻¹)*(v:Rat)⁻¹) (slot_cap_nonneg (J:=J))
    (J.ordinary_slot_coeff paint ink 1 i z (fun u y=>(T.rows a).weight u y z)
      (C.κ/20) (norm_pos (C:=C)) (T.direction_normal_floor t scale protect i)
      (fun y h=>T.slot_terminal_edge_pos t scale protect y z h) (fun u y=>T.boxed a0 a1 u y z))

private noncomputable def crossPairs (g v : Nat) :=
  (List.finRange g).flatMap fun i=>(List.finRange v).map fun y=>(i,y)

noncomputable def weightedSlotMenu (r : Nat) : List (BulkColumn v g 5) := open Classical in
  ((crossPairs g v).filter fun q => decide
    (¬Within (hubIncidence (rosterHome A.hub)) (r+r) (.inr q.1) (.inl q.2))).map
    fun q=>T.weightedSlotColumn t scale protect a0 a1 q.1 q.2

theorem weighted_slot_count (r : Nat) :
    (T.weightedSlotMenu t scale protect a0 a1 r).length≤g*v := by
  unfold weightedSlotMenu
  rw [List.length_map]
  apply Nat.le_trans (List.length_filter_le _ _)
  unfold crossPairs
  apply Nat.le_trans (flatMap_length_bound _ _ v (fun _ _=>?_))
  all_goals simp only [List.length_map,List.length_finRange,Nat.le_refl]

theorem weighted_slot_mem (r : Nat) (i : Fin g) (z : Fin v)
    (far : ¬Within (hubIncidence (rosterHome A.hub)) (r+r) (.inr i) (.inl z)) :
    T.weightedSlotColumn t scale protect a0 a1 i z∈T.weightedSlotMenu t scale protect a0 a1 r := by
  classical
  exact List.mem_map.mpr ⟨(i,z),List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map_of_mem (List.mem_finRange _)⟩,decide_eq_true far⟩,rfl⟩

theorem weighted_slot_ready (r : Nat) :
    ∀ Y∈T.weightedSlotMenu t scale protect a0 a1 r,
      Y.Calibrated (markedSlotNormalizer C) ∧ Y.Far (rosterHome A.hub) r ∧ Y.arity=2 := by
  classical
  intro Y h
  obtain ⟨⟨i,z⟩,hy,rfl⟩ := List.mem_map.mp h
  have f : ¬Within (hubIncidence (rosterHome A.hub)) (r+r) (.inr i) (.inl z) :=
    of_decide_eq_true (List.mem_filter.mp hy).2
  have e := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr J.v0))
  have room : 4*(C.κ/20)⁻¹≤(markedSlotNormalizer C:Rat) :=
    (natCeil_between _ (Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (norm_pos (C:=C)))))).1
  have pos := Rat.le_of_lt (Rat.inv_pos.mpr (norm_pos (C:=C)))
  have c : (v:Rat)*(2*(C.κ/20)⁻¹*(v:Rat)⁻¹)≤(markedSlotNormalizer C:Rat) := by
    rw [show (v:Rat)*(2*(C.κ/20)⁻¹*(v:Rat)⁻¹)=2*(C.κ/20)⁻¹ by grind]
    grind
  exact ⟨⟨show 0<2 from by decide,c,c⟩,
    J.ordinary_slot_clean paint ink 1 i z (fun u y=>(T.rows a).weight u y z) _ r f,rfl⟩

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
