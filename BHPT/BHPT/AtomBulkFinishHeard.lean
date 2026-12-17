module
public import BHPT.AtomBulkFinishListen

@[expose] public section

/-! # Read both the source-role and unweighted denominators out of
one actual old-pin exposure. The clocks of the two shores are
not identified. Only a legal pair of old predecessors is required
to read a denominator. -/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary PinColor BulkPattern
variable {v g c K r : Nat} {P : NativeAnchorPaint v g c} {B : BulkPaint v g c}
    {s p α a C η δ : Rat} {t : Fin c} {Q : Name v g→Name v g→Prop}
    {st : BulkStatus v g} {σ : BulkTape v g c} {J : List (BulkWriter v p)}




namespace BulkSnapshot
variable (H : BulkSnapshot B P t s C a)

/-- The precise surcharge of the actual unweighted menu. -/
def unitError (C δ e : Rat) : Rat := 3*δ+C^5*(4*e)

/-- Including one ordinary edge tag with its true inverse mass. -/
def registerError (C α δ e : Rat) : Rat := 3*δ+C^5*(α^3*C)*(4*e)

def fullError (v : Nat) (C δ e : Rat) (j k : Nat) : Rat :=
  unitError C δ e+((j+2*k:Nat):Rat)*C/(v:Rat)

structure Heard (H : BulkSnapshot B P t s C a) (Q : Name v g→Name v g→Prop) (r : Nat)
    (z : Fin v) (J : List (BulkWriter v p)) (K : Nat) (α δ e : Rat)
    (st : BulkStatus v g) (σ : BulkTape v g c) : Prop where
  screens : H.Screens Q r z J K α (registerError C α δ e) st σ
  units : ∀ Y∈H.rate.denominators Q r z,
    BulkSpokes.SeenPair B.bank B.rounds s H.slotKeep P st σ (unitError C δ e) Y

theorem heard (Q : Name v g→Name v g→Prop) (r : Nat) (z : Fin v)
    (J : List (BulkWriter v p)) (K : Nat) (big : 1≤α) {e : Rat} (e0 : 0≤e)
    (real : ∀ Y∈H.rate.registers Q r z J K big,
      Box (scoreOf (Y.colorRows B.stock st) σ -
        Y.predictedTaggedMass B.bank B.rounds B.stock (allNativePorts v g) B.keepRate)
        (3*δ+((v^Y.free:Nat):Rat)*(Y.range*((Y.tags.length:Rat)*e)))) :
    H.Heard Q r z J K α δ e st σ := by
  rw [H.keep,H.stocks] at real
  refine ⟨⟨big,?_⟩,?_⟩
  · exact H.rate.budget_pair Q r z _ _ _ e0
      (fun Y m => real Y (List.mem_append_right _ m))
  intro Y m
  have h := H.rate.unit_shape Q r z m
  have size : (Y.tags.length:Rat)≤4 := Rat.natCast_le_natCast.mpr h.1.2.1
  apply (real Y (List.mem_append_left _ m)).weaken
  rw [←Rat.mul_assoc,h.2]
  exact rat_add_le Rat.le_refl (Rat.mul_le_mul_of_nonneg_left
    (Rat.mul_le_mul_of_nonneg_right size e0) (Rat.pow_nonneg H.rate.C0))

variable {H} {z : Fin v} {e : Rat} (seen : H.Heard Q r z J K α δ e st σ)

include seen in
theorem Heard.whole (i : Fin g) (D : Trace v) (two : D.length≤2)
    (good : FixedQueryGood Q r i D) (norm : anchorSum P.base=(v:Rat)) {j k : Nat}
    (slot : anchorReject (P.staticSlot i)≤j) (edge : ∀ x,anchorReject (P.queryEdge x)≤k) :
    Box (anchorSum (((aux P).tags st σ).raw i D)-(v:Rat))
      (fullError v C δ e j k*(v:Rat)) := by
  let W := fixedQueryWindow Q r
  let E := (aux P).unitInk W
  have room := H.rate.allowance Q r
  have lit := (aux P).query_mem z W E _ H.rate.budget0 room i D (by omega)
  have den := P.prepared_short_denominator_shore B.bank B.rounds s H.slotKeep z W i D C _
    (unitError C δ e) H.rate.budget0 (room i D) H.prepared H.prot
    (fun _ l => H.fresh_pos l) (fun _ m _ l d => H.direct_pos m l d)
    st σ (H.bounded st σ) two norm (seen.units _ lit)
  have zero : anchorReject (W i D)=0 := zero_window_loss good
  have cnt := P.static_reject_bound (W i D) i D j k slot (fun x _ => edge x)
  rw [zero,Nat.zero_add] at cnt
  have dle := Nat.le_trans cnt (Nat.add_le_add_left (Nat.mul_le_mul_right k two) j)
  rw [zero,Rat.natCast_ofNat,Rat.zero_mul,Rat.add_zero] at den
  apply den.weaken
  have inv0 := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr H.rate.v0))
  exact Rat.mul_le_mul_of_nonneg_right (rat_add_le Rat.le_refl
    (Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr dle) H.rate.C0) inv0)) Rat.natCast_nonneg

end BulkSnapshot
end BHPT.AtomPrep.PinMerge
