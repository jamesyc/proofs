module
public import BHPT.AtomAnchorRunPolicy
public import BHPT.AtomAnchorCalibratedRows

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor
variable {v g c : Nat}

/-- The two direct-purchase colors are not the protected terminal
color, independently of whether their desired rates are nonzero. -/
structure NativeAnchorPaint.PrivateInk (P : NativeAnchorPaint v g c) : Prop where
  slot : ∀ i y,P.slotColor≠(P.stock (guestSlotPort i y)).terminal
  edge : ∀ e,P.directColor≠(P.stock (physicalPort e)).terminal

private theorem protected_color_tag_zero (C : ColorStock c) (s : VacancyState) (a : Fin c)
    (tape : Option (Fin c)→Bool) (p : s.protectedBit=true) (ne : a≠C.terminal) :
    C.finiteTag s a tape=0 := by
  have no : ¬some C.terminal=some a := fun e => ne (Option.some.inj e).symm
  unfold ColorStock.finiteTag ColorStock.finiteChoice
  rw [ite_eq_left p]
  simp [indicator,no]

theorem NativeAnchorPaint.slot_zero_protected (P : NativeAnchorPaint v g c) (C : P.PrivateInk)
    (st : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool)
    (i : Fin g) (y : Fin v) (h : (st (guestSlotPort i y)).protectedBit=true) :
    (P.tags st σ).slot i y=0 := by
  have z := protected_color_tag_zero (P.stock (guestSlotPort i y)) (st (guestSlotPort i y))
    P.slotColor (fun k => σ (guestSlotPort i y,k)) h (C.slot i y)
  simp only [NativeAnchorPaint.tags,colorTapeTag,z,Rat.mul_zero,ite_self]

theorem NativeAnchorPaint.edge_zero_protected (P : NativeAnchorPaint v g c) (C : P.PrivateInk)
    (st : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool)
    (x y : Fin v) (ne : x≠y) (h : (st (physicalPort (Edge.ofDistinct x y ne))).protectedBit=true) :
    (P.tags st σ).direct x y=0 := by
  let e := Edge.ofDistinct x y ne
  have z := protected_color_tag_zero (P.stock (physicalPort e)) (st (physicalPort e))
    P.directColor (fun k => σ (physicalPort e,k)) h (C.edge e)
  simp only [NativeAnchorPaint.tags,dite_eq_left ne]
  change (if P.staticEdge e then P.directScale e*
    (P.stock (physicalPort e)).finiteTag (st (physicalPort e)) P.directColor
      (fun a=>σ (physicalPort e,a)) else 0)=0
  rw [z,Rat.mul_zero,ite_self]

theorem NativeAnchorPaint.PrivateInk.blocked {P : NativeAnchorPaint v g c}
    (C : P.PrivateInk) (hosts : Fin g→List (Fin v)) (edges : List (Edge v)) :
    ((P.blockSkeleton hosts edges).withInverseDensities).PrivateInk := ⟨C.slot,C.edge⟩

end BHPT.AtomPrep.PinMerge

namespace BHPT.AtomPrep.FamilyAnchorState
open Coins Nibble PinMerge PinColor
variable {g K v c : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)}

/-- All ports spent after preliminary old placements genuinely had
a true keep bit on the selected outer tape. It says nothing about
the original sparse placements made before color exposure. -/
structure KeepsNew (k : NativePort v g→Bool) (A : NativeAnchorState D v O E) : Prop where
  slots : ∀ i y,y∈A.cur.S.newSlots i→k (guestSlotPort i y)=true
  edges : ∀ e,e∈A.cur.S.liveDirect→k (physicalPort e)=true

namespace KeepsNew

theorem advance {A : NativeAnchorState D v O E} {k : NativePort v g→Bool} (H : KeepsNew k A)
    (good : D.Sound) (i : Fin g) {hk p} (R : A.cur.AnchorRow i hk p)
    (u : Fin v) (pos : 0<R.mass u) (P : NativeAnchorPaint v g c) (C : P.PrivateInk)
    (st : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool)
    (protection : ∀ x,(st x).protectedBit= !(k x))
    (tags : R.tags=P.tags st σ) : KeepsNew k (A.next good i R u pos) := by
  let W := (R.paid u pos).val
  have h := (AnchorGuardStock.law_support W.positive).2
  have ks : k (guestSlotPort i W.site)=true := by
    by_cases ok : k (guestSlotPort i W.site)=true
    · exact ok
    · have b : (st (guestSlotPort i W.site)).protectedBit=true := by
        rw [protection]
        cases z : k _ <;> simp_all
      have gone := P.slot_zero_protected C st σ i W.site b
      have nothing : R.tags.slot i W.site=0 :=
        (congrArg (fun t : AnchorTags v g => t.slot i W.site) tags).trans gone
      exact False.elim (h (PinMerge.AnchorTags.raw_zero_slot R.tags i _ _ nothing))
  have ke (x : Fin v) (m : x∈(A.cur.A i).2.directLabels hk) : k (physicalPort (Edge.ofDistinct x W.site (W.directNe x m)))=true := by
    let e := Edge.ofDistinct x W.site (W.directNe x m)
    by_cases ok : k (physicalPort e)=true
    · exact ok
    · have b : (st (physicalPort e)).protectedBit=true := by
        rw [protection]
        cases z : k _ <;> simp_all
      have gone := P.edge_zero_protected C st σ x W.site (W.directNe x m) b
      have nothing : R.tags.direct x W.site=0 :=
        (congrArg (fun t : AnchorTags v g => t.direct x W.site) tags).trans gone
      exact False.elim (h (PinMerge.AnchorTags.raw_zero_edge R.tags i _ m nothing))
  constructor
  · intro j y hy
    change y∈(if j=i then W.site::A.cur.S.newSlots j else A.cur.S.newSlots j) at hy
    by_cases e : j=i
    · subst j
      rw [ite_eq_left rfl] at hy
      rcases List.mem_cons.mp hy with rfl|z
      · exact ks
      · exact H.slots i y z
    · rw [ite_eq_right e] at hy
      exact H.slots j y hy
  · intro e he
    change e∈A.cur.S.liveDirect++edgesAtAnchor ((A.cur.A i).2.directLabels hk) W.site W.directNe at he
    rcases List.mem_append.mp he with h|h
    · exact H.edges e h
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
      exact ke x.val x.property

end KeepsNew

namespace NativeAnchorRun
variable {A B : NativeAnchorState D v O E} {k : NativePort v g→Bool} {p : Rat}
    {good : D.Sound} {W : List (Fin g)}

theorem reached_keeps_new (R : NativeAnchorRun good p A W) (first : KeepsNew k A)
    (P : NativeAnchorPaint v g c) (C : P.PrivateInk)
    (st : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool)
    (protection : ∀ x,(st x).protectedBit= !(k x))
    (I : NativeAnchorState D v O E→Prop) (X : StepRule D v O E p)
    (tape : R.Consistent I (fun V i h row => row.tags=P.tags st σ ∧ X V i h row))
    {u : Trace v} (reached : R.Reaches B u) : KeepsNew k B := by
  induction R generalizing u with
  | finish V _ =>
    cases u with
    | nil =>
      have e : B=V := reached
      exact e.symm ▸ first
    | cons _ _ => exact False.elim reached
  | draw V i U hh row next ih =>
    cases u with
    | nil => exact False.elim reached
    | cons y tail =>
      obtain ⟨pos,h⟩ := reached
      have future := first.advance good i row y pos P C st σ protection tape.2.1.1
      exact ih y pos future (tape.2.2 y pos) h

end NativeAnchorRun
end BHPT.AtomPrep.FamilyAnchorState
