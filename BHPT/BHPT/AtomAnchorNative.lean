module
public import BHPT.AtomAnchorLiveLaw

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g c : Nat}

theorem PinBank.vacant_false_of_selected {l r : Nat} (B : PinBank l r) (n d : Nat)
    (keep : Port l r→Bool) (ω : PlanAddress (B.prepared n keep).colored.length→Bool)
    (k : Fin (B.prepared n keep).colored.length) (u : Port l r)
    (live : (executePlan (B.prepared n keep).plan (readPlan ω) d).mask k=true)
    (inCopy : touch u (B.prepared n keep).colored[k.val].1) :
    (B.portState n d keep u ω).vacant=false := by
  let P := B.prepared n keep
  let L := markCopies (fun i : Fin P.colored.length => P.colored[i.val].1) (fun e => decide (touch u e))
  let M := (executePlan P.plan (readPlan ω) d).mask
  have m : k∈L := List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true inCopy⟩
  have on : L.any M=true := List.any_eq_true.mpr ⟨k,m,live⟩
  change Bool.not (L.any M)=false
  rw [on]
  decide

theorem ColorStock.occupied_tag_zero (B : ColorStock c) (s : VacancyState) (a : Fin c)
    (σ : Option (Fin c)→Bool) (used : s.vacant=false) :
    B.finiteTag s a σ=0 := by
  have hp : s.protectedBit=false := by
    cases e : s.protectedBit
    · rfl
    · exact False.elim (Bool.noConfusion ((s.protected_vacant e).symm.trans used))
  simp [ColorStock.finiteTag,ColorStock.finiteChoice,hp,used,indicator]

theorem pin_native_slots (a : PinName v g) :
    right (pinLine a)=guestSlotPort a.guest a.tip := rfl

theorem pin_native_edges (a : PinName v g) :
    left (pinLine a)=physicalPort a.edge := rfl

structure NativeAnchorPaint (v g c : Nat) where
  stock : NativePort v g→ColorStock c
  staticSlot : Fin g→Fin v→Bool
  staticEdge : Edge v→Bool
  slotColor : Fin c
  directColor : Fin c
  base : Fin v→Rat
  slotScale : Fin g→Fin v→Rat
  directScale : Edge v→Rat

def NativeAnchorPaint.tags (P : NativeAnchorPaint v g c) (state : NativePort v g→VacancyState)
    (σ : ColorAddress (NativePort v g) c→Bool) : AnchorTags v g where
  base := P.base
  slot i y := if P.staticSlot i y then P.slotScale i y*
    (colorTapeTag P.stock state (guestSlotPort i y,P.slotColor)).eval σ else 0
  direct x y := if z : x≠y then
    let e := Edge.ofDistinct x y z
    if P.staticEdge e then P.directScale e*
      (colorTapeTag P.stock state (physicalPort e,P.directColor)).eval σ else 0
    else 0

theorem NativeAnchorPaint.slot_zero_fixed (P : NativeAnchorPaint v g c)
    (state : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool)
    (i : Fin g) (y : Fin v) (h : P.staticSlot i y=false) :
    (P.tags state σ).slot i y=0 := by simp [NativeAnchorPaint.tags,h]

theorem NativeAnchorPaint.edge_zero_fixed (P : NativeAnchorPaint v g c)
    (state : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool)
    (x y : Fin v) (z : x≠y) (h : P.staticEdge (Edge.ofDistinct x y z)=false) :
    (P.tags state σ).direct x y=0 := by simp [NativeAnchorPaint.tags,z,h]

theorem NativeAnchorPaint.slot_zero_occupied (P : NativeAnchorPaint v g c)
    (state : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool)
    (i : Fin g) (y : Fin v) (h : (state (guestSlotPort i y)).vacant=false) :
    (P.tags state σ).slot i y=0 := by
  unfold NativeAnchorPaint.tags
  have u := ColorStock.occupied_tag_zero (P.stock (guestSlotPort i y))
    (state (guestSlotPort i y)) P.slotColor (fun a => σ (guestSlotPort i y,a)) h
  simp only [colorTapeTag,u,Rat.mul_zero,ite_self]

theorem NativeAnchorPaint.edge_zero_occupied (P : NativeAnchorPaint v g c)
    (state : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool)
    (x y : Fin v) (z : x≠y) (h : (state (physicalPort (Edge.ofDistinct x y z))).vacant=false) :
    (P.tags state σ).direct x y=0 := by
  simp only [NativeAnchorPaint.tags,dite_eq_left z]
  let e := Edge.ofDistinct x y z
  have u := ColorStock.occupied_tag_zero (P.stock (physicalPort e))
    (state (physicalPort e)) P.directColor (fun a => σ (physicalPort e,a)) h
  change (if P.staticEdge e then P.directScale e *
    (P.stock (physicalPort e)).finiteTag (state (physicalPort e)) P.directColor (fun a => σ (physicalPort e,a)) else 0)=0
  rw [u,Rat.mul_zero,ite_self]

/-- Every matched pin, including a surplus entry not eventually
paid, blocks both native resources in the following stage. -/
theorem NativeAnchorPaint.selected_pins_block_both (P : NativeAnchorPaint v g c)
    (H : List (HubPlacement v g)) (B : NativeBank v g) (names : B.named (rosterHome H))
    (n d : Nat) (keep : NativePort v g→Bool) (ω : PlanAddress (B.prepared n keep).colored.length→Bool)
    (σ : ColorAddress (NativePort v g) c→Bool) (h : HubPlacement v g)
    {k : Fin (B.prepared n keep).colored.length} (selected : k∈nativeHubSelectedCopies B n d keep ω h) :
    let p := B.fiberName (rosterHome H) names n keep k
    let T := P.tags (fun u => B.portState n d keep u ω) σ
    T.slot p.guest p.tip=0 ∧ T.direct p.host p.tip=0 := by
  let p := B.fiberName (rosterHome H) names n keep k
  let state := fun u => B.portState n d keep u ω
  have e := B.fiber_name_line (rosterHome H) names n keep k
  have live := (List.mem_filter.mp selected).2
  have s : touch (guestSlotPort p.guest p.tip) (B.prepared n keep).colored[k.val].1 := by
    rw [e,←pin_native_slots]
    exact .inr rfl
  have a : touch (physicalPort p.edge) (B.prepared n keep).colored[k.val].1 := by
    rw [e,←pin_native_edges]
    exact .inl rfl
  exact ⟨P.slot_zero_occupied state σ p.guest p.tip (B.vacant_false_of_selected n d keep ω k _ live s),
    P.edge_zero_occupied state σ p.host p.tip p.distinct (B.vacant_false_of_selected n d keep ω k _ live a)⟩

end BHPT.AtomPrep.PinMerge
