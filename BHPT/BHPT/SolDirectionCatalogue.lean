module
public import BHPT.SolMeasuredSurveyReceipt
public import BHPT.TerminalTailCatalogue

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

theorem direction_actual_gate (i : Fin g) (z : Fin v) :
    (paint).density (guestSlotPort i z,1)=TipPlan.gate T.colors i z := by
  rw [T.colors.exact_color_density,T.colors.slot_colors]
  rfl

theorem direction_normal_floor (i : Fin g) (y : Fin v) :
    C.κ/20≤(paint).density (guestSlotPort i y,ink) := by
  rw [T.colors.exact_color_density]
  exact TipBook.ordinary_color_floor T.colors t scale protect y i

theorem direction_terminal_pos (i : Fin g) (z : Fin v) :
    0<(paint).density (guestSlotPort i z,1) := by
  rw [T.direction_actual_gate t scale protect]
  have non := T.colors.terminal_nonneg i z
  have κ := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
  unfold TipPlan.gate
  grind

private theorem pad_pos : 0<C.κ/20 :=
  Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))

include J in
private theorem cap_nonneg : 0≤(2*(C.κ/20)⁻¹)*(v:Rat)⁻¹ :=
  Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (pad_pos (C:=C)))))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr J.v0)))

noncomputable def weightedDirectionFork (a : Rat) (y z : Fin v) :=
  J.ordinaryDirectionFork paint ink 1 y z (fun u=>(T.rows a).weight u y z)

/-- Pre-anchor weighted ordinary I(direction) probe, with the
terminal gate on the actual tape and the coefficients on immutable
paper parent names. -/
noncomputable def weightedDirectionColumn (y z : Fin v) : BulkColumn v g 5 :=
  (T.weightedDirectionFork t scale protect a y z).column paint
    ((2*(C.κ/20)⁻¹)*(v:Rat)⁻¹) (cap_nonneg (J:=J))
    (J.ordinary_direction_coeff paint ink 1 y z (fun u=>(T.rows a).weight u y z)
      (C.κ/20) (pad_pos (C:=C))
      (fun i=>T.direction_normal_floor t scale protect i y)
      (fun i=>T.direction_terminal_pos t scale protect i z) (fun u=>T.boxed a0 a1 u y z))

include J in
private theorem weighted_cap (guests : g≤2*v) :
    (v:Rat)*((2*(C.κ/20)⁻¹)*(v:Rat)⁻¹)≤(markedSlotNormalizer C:Rat) ∧
      (g:Rat)*((2*(C.κ/20)⁻¹)*(v:Rat)⁻¹)≤(markedSlotNormalizer C:Rat) := by
  let k := (2*(C.κ/20)⁻¹)*(v:Rat)⁻¹
  have pos := Rat.le_of_lt (Rat.inv_pos.mpr (pad_pos (C:=C)))
  have z : 0≤k := cap_nonneg (J:=J)
  have eq : (v:Rat)*k=2*(C.κ/20)⁻¹ := by
    have e := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr J.v0))
    unfold k
    grind
  have room : 4*(C.κ/20)⁻¹≤(markedSlotNormalizer C:Rat) :=
    (natCeil_between _ (Rat.mul_nonneg (by decide) pos)).1
  constructor
  · rw [eq]
    grind
  · have h := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr guests) z
    simp only [Rat.natCast_mul,Rat.natCast_ofNat,Rat.mul_assoc,eq] at h
    exact Rat.le_trans h (by rwa [←Rat.mul_assoc,
      show (2:Rat)*2=4 by change ((2:Nat):Rat)*((2:Nat):Rat)=((4:Nat):Rat); rw [←Rat.natCast_mul]])

noncomputable def weightedDirectionMenu (r : Nat) : List (BulkColumn v g 5) := open Classical in
  ((FrozenOrigins.tailPairs v v).filter fun q => decide
    (¬Within (hubIncidence (rosterHome A.hub)) (r+r) (.inl q.1) (.inl q.2))).map
    fun q=>T.weightedDirectionColumn t scale protect a0 a1 q.1 q.2

theorem weighted_direction_count (r : Nat) :
    (T.weightedDirectionMenu t scale protect a0 a1 r).length≤v*v := by
  unfold weightedDirectionMenu
  rw [List.length_map,←FrozenOrigins.tail_pairs_length]
  exact List.length_filter_le _ _

theorem weighted_direction_mem (r : Nat) (y z : Fin v)
    (far : ¬Within (hubIncidence (rosterHome A.hub)) (r+r) (.inl y) (.inl z)) :
    T.weightedDirectionColumn t scale protect a0 a1 y z∈T.weightedDirectionMenu t scale protect a0 a1 r := by
  classical
  exact List.mem_map.mpr ⟨(y,z),List.mem_filter.mpr ⟨FrozenOrigins.tail_pair_mem y z,decide_eq_true far⟩,rfl⟩

theorem weighted_direction_ready (r : Nat) (guests : g≤2*v) :
    ∀ Y∈T.weightedDirectionMenu t scale protect a0 a1 r,
      Y.Calibrated (markedSlotNormalizer C) ∧ Y.Far (rosterHome A.hub) r ∧ Y.arity=2 := by
  classical
  intro Y h
  obtain ⟨⟨y,z⟩,hy,rfl⟩ := List.mem_map.mp h
  have f : ¬Within (hubIncidence (rosterHome A.hub)) (r+r) (.inl y) (.inl z) :=
    of_decide_eq_true (List.mem_filter.mp hy).2
  have c := weighted_cap (J:=J) (C:=C) guests
  exact ⟨⟨show 0<2 from by decide,c.1,c.2⟩,
    J.ordinary_direction_clean paint ink 1 y z (fun u=>(T.rows a).weight u y z) _ r f,rfl⟩

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
