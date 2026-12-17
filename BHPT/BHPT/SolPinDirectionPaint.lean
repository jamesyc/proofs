module
public import BHPT.SolSignedPinIRegister

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Coins Nibble PinMerge PinColor PinSample Binary TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (a : Rat)

local notation "paint" => T.colors.bulkPaint t scale protect

noncomputable def directionPinAverage (y z : Fin v) (h : A.HostHub) : Rat :=
  ((List.finRange h.val.pins).map fun j=>J.route.pinPart
    (T.dTask a (fun _=>true) y z) h j y).sum*(h.val.pins:Rat)⁻¹

include T in
theorem direction_pin_average_unit (a0 : 0<a) (a1 : a≤C.leaf) (y z : Fin v) (h : A.HostHub) :
    Box (T.directionPinAverage a y z h) 1 := by
  unfold directionPinAverage
  let inv := (h.val.pins:Rat)⁻¹
  have ui : 0≤inv := by
    by_cases h0 : h.val.pins=0
    · change 0≤(h.val.pins:Rat)⁻¹
      rw [h0,Rat.natCast_ofNat]; decide +kernel
    · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero h0)))
  have cap (j : Fin h.val.pins) (_ : j∈List.finRange h.val.pins) :
      Box (J.route.pinPart (T.dTask a (fun _=>true) y z) h j y) 1 :=
    J.route.weight_box (T.dTask a (fun _=>true) y z) (by decide) (T.dCap a0 a1 _ y z) _ _
  have l := sum_box (List.finRange h.val.pins) _ _ cap
  rw [rat_sum_const,List.length_finRange,Rat.mul_one] at l
  have q := l.mul (show Box inv inv from ⟨by grind,Rat.le_refl⟩)
  change Box _ ((h.val.pins:Rat)*(h.val.pins:Rat)⁻¹) at q
  apply q.weaken
  by_cases e : h.val.pins=0
  · rw [e,Rat.natCast_ofNat,Rat.zero_mul]
    decide
  · rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero e)))]
    exact Rat.le_refl

variable (tag : Fin 5) (D₀ : Nat) (deg : ∀ x,(rosterIncidence A.hub x).length≤D₀)
    (nd : (A.hub.map hubKey).Nodup)

noncomputable def directionPinPaintColumn (a0 : 0<a) (a1 : a≤C.leaf)
    (y z : Fin v) : BulkColumn v g 5 where
  count := A.hub.length
  arity := D₀+2
  key i := .inr (A.hub.get i).guest
  coverage L no Y hit := Nat.le_trans (bulk_roster_width A.hub nd D₀ deg L no Y hit)
    (Nat.mul_le_mul_right _ (Nat.le_succ _))
  wires i := [BulkWinner.wire (A.hub.get i) y tag,.color (guestSlotPort (A.hub.get i).guest z) 1]
  width _ := Nat.le_add_left _ _
  reads := by
    intro i p x
    simp only [List.mem_cons,List.not_mem_nil,or_false] at x
    rcases x with rfl|rfl
    · rw [BulkWinner.pair]; exact .inl rfl
    · rw [BulkGauge.slot]; exact .inl rfl
  coeff i := (v:Rat)⁻¹*T.directionPinAverage a y z ⟨A.hub.get i,List.get_mem _ _⟩
  cap := (v:Rat)⁻¹
  cap0 := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr J.v0))
  small i := by
    have p := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr J.v0))
    have q := (show Box (v:Rat)⁻¹ (v:Rat)⁻¹ from ⟨by grind,Rat.le_refl⟩).mul
      (T.direction_pin_average_unit a a0 a1 y z ⟨_,List.get_mem _ i⟩)
    rwa [Rat.mul_one] at q

theorem direction_pin_paint_far (a0 : 0<a) (a1 : a≤C.leaf)
    (y z : Fin v) (r : Nat) (apart : ¬Within (hubIncidence (rosterHome A.hub)) (r+r) (.inl y) (.inl z)) :
    (T.directionPinPaintColumn a tag D₀ deg nd a0 a1 y z).Far (rosterHome A.hub) r := by
  intro i
  refine List.pairwise_cons.mpr ⟨?_,List.pairwise_singleton _ _⟩
  intro p m
  change p∈[BulkWire.color (guestSlotPort (A.hub.get i).guest z) 1] at m
  rw [List.mem_singleton.mp m]
  exact BulkGauge.fork (.inr (BulkWinner.pair _ y tag)) (.inr (BulkGauge.slot _ z 1)) apart

theorem direction_pin_paint_calibrated (a0 : 0<a) (a1 : a≤C.leaf)
    (y z : Fin v) (guests : g≤2*v) :
    (T.directionPinPaintColumn a tag D₀ deg nd a0 a1 y z).Calibrated (2*(D₀+1)) := by
  have h : A.hub.length≤2*(D₀+1)*v := by
    apply Nat.le_trans (bulk_roster_length A.hub nd D₀ deg)
    rw [Nat.mul_assoc,Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ guests
  have v0 := Rat.natCast_pos.mpr J.v0
  have iv := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt v0)
  refine ⟨show 0<D₀+2 by omega,?_,?_⟩
  · change (v:Rat)*(v:Rat)⁻¹≤_
    rw [iv]
    exact Rat.natCast_le_natCast.mpr (show 1≤2*(D₀+1) by omega)
  · have p := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h)
      (Rat.le_of_lt (Rat.inv_pos.mpr v0))
    rw [Rat.natCast_mul,Rat.mul_assoc,iv,Rat.mul_one] at p
    exact p

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
