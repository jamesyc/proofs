module
public import BHPT.AtomBulkFinishSnapshot

@[expose] public section

/-! # Concrete observation at an arbitrary paid prefix -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary PinColor BulkPattern
variable {v g c K r : Nat} {P : NativeAnchorPaint v g c} {B : BulkPaint v g c}
    {s p α a C η δ : Rat} {t : Fin c} {Q : Name v g→Name v g→Prop}
    {st : BulkStatus v g} {σ : BulkTape v g c} {J : List (BulkWriter v p)}


namespace BulkSnapshot
variable (H : BulkSnapshot B P t s C a)

theorem cube0 {α : Rat} (h : 1≤α) : 0≤α^3 := Rat.pow_nonneg (Rat.le_trans (by decide) h)

structure Screens (H : BulkSnapshot B P t s C a) (Q : Name v g→Name v g→Prop) (r : Nat) (z : Fin v)
    (J : List (BulkWriter v p)) (K : Nat) (α δ : Rat)
    (st : BulkStatus v g) (σ : BulkTape v g c) : Prop where
  one : 1≤α
  scored : ∀ X∈H.rate.menu Q r z (BulkWriter.profiles J K α) (cube0 one)
    (fun _ m => BulkWriter.profile_priced J K α one m),BulkSpokes.SeenPair B.bank B.rounds s H.slotKeep P st σ δ X

/-- Actual normalization, before simplifying the loss terms by
uniform partner and guard widths. -/
def bill (v : Nat) (C β η δ : Rat) (d l : Nat) : Rat :=
  (η*(β*C)+2*((d:Rat)*C^4)*(β*C)/(v:Rat))+
    (δ+(l:Rat)*(C*(β*C))/(v:Rat))

structure Level {P : NativeAnchorPaint v g c} {C : Rat} (i : Fin g) (L : Trace v) (allowed : Fin v→Bool)
    (st : BulkStatus v g) (σ : BulkTape v g c) (η : Rat) : Prop where
  full : Box (anchorSum (((aux P).tags st σ).raw i L)-(v:Rat)) (η*(v:Rat))
  room : η*(v:Rat)+(anchorReject allowed:Rat)*C^4≤(v:Rat)/2

variable {H} {z : Fin v} (Y : H.Screens Q r z J K α δ st σ)
  {i : Fin g} {D : Trace v} {allowed : Fin v→Bool}
  (m : Level (P:=P) (C:=C) i D allowed st σ η)
  (two : D.length≤2) {f : Fin v→Rat} (inMenu : f∈BulkWriter.profiles J K α)

namespace Screens

include Y in
theorem widen (y : Fin v) : ∀ f∈BulkWriter.profiles J K α,Box (f y) (α^3*C) := by
  intro f l
  have hi := Rat.mul_le_mul_of_nonneg_left H.rate.one (cube0 Y.one)
  rw [Rat.mul_one] at hi
  exact (BulkWriter.profile_priced J K α Y.one l y).weaken hi

include Y m two inMenu in
theorem without (far : FixedQueryGood Q r i D) :
    Box (anchorObserve (((aux P).tags st σ).raw i D) allowed f-
      anchorSum (fun y => P.base y*f y)/(v:Rat))
      (bill v C (α^3) η δ (anchorReject allowed)
        (anchorReject (P.queryLegal (fixedQueryWindow Q r i D) i D))) := by
  let W := fixedQueryWindow Q r
  let b : Fin g→List (Fin v)→Fin v→Rat := fun _ _ => f
  let cap := BulkSpokes.limit v C (α^3)
  have b0 := cube0 Y.one
  have M0 := H.rate.limit0 b0
  have room := H.rate.small Q r f b0 (BulkWriter.profile_priced J K α Y.one inMenu)
  apply P.prepared_weighted_average_shore B.bank B.rounds s H.slotKeep z W b i D (good_fixed_window far)
    two cap M0 (room i D) H.prepared H.prot (fun _ a => H.fresh_pos a)
    (fun _ a _ h d => H.direct_pos a h d) st σ allowed C (α^3*C) η δ (H.bounded st σ)
    (fun y => Y.widen y f inMenu) m.full m.room
  apply Y.scored
  apply H.rate.sub Q r z _ _ _ inMenu
  apply List.mem_append_left
  exact (aux P).query_mem z W ((aux P).shortInk W b) cap M0 room i D (by omega)

include Y m two inMenu in
theorem withEdge (x : Fin v) (far : FixedQueryGood Q r i (D++[x])) :
    Box (anchorObserve (((aux P).tags st σ).raw i D) allowed
      (fun y => f y*(aux P).probe t st σ i x y)-
      anchorSum (fun y => P.base y*f y)/(v:Rat))
      (bill v C (α^3) η δ (anchorReject allowed)
        (anchorReject (P.queryLegal (fixedQueryWindow Q r i (D++[x])) i (D++[x])))) := by
  let W := fixedQueryWindow Q r i (D++[x])
  let cap := BulkSpokes.limit v C (α^3)
  have b0 := cube0 Y.one
  have M0 := H.rate.limit0 b0
  have weight := BulkWriter.profile_priced J K α Y.one inMenu
  have room := H.rate.extra_room Q r f b0 weight
  have eq : BulkSpokes.rate t f i D x t=f := ite_eq_left rfl
  have rx := room i D x t
  rw [eq] at rx
  apply P.prepared_probe_average_shore B.bank B.rounds s H.slotKeep z x t W allowed (good_fixed_window far)
    f i D two cap M0 rx H.prepared H.prot (fun _ k => H.fresh_pos k)
    (fun _ k _ h d => H.direct_pos k (List.mem_append_left _ h) d)
    (fun _ k d => H.normal_pos k (List.mem_append_right _ (List.mem_singleton_self x)) d)
    st σ C (α^3*C) (α^3*C) η δ (H.bounded st σ) (fun y => Y.widen y f inMenu)
    (fun y => (weight y).mul (H.probe_cap i x y)) m.full m.room
  apply Y.scored
  apply H.rate.sub Q r z _ _ _ inMenu
  apply List.mem_append_right
  have obs := (aux P).probe_mem z Q r (BulkSpokes.rate t f) cap M0 room i D x t two
  simp only [BulkSpokes.rate,ite_true] at obs
  exact obs

end Screens
end BulkSnapshot
end BHPT.AtomPrep.PinMerge
