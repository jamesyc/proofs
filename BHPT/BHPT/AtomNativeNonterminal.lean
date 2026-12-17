module
public import BHPT.AtomAnchorProtected
public import BHPT.AtomOldPinProtected

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor
variable {v g c : Nat}

/-- Native Boolean permission meaning this actual painted port does
not bear its terminal color, whether kept/protected or occupied. -/
def notTerminal (stock : NativePort v g→ColorStock c) (st : NativePort v g→VacancyState)
    (σ : ColorAddress (NativePort v g) c→Bool) (u : NativePort v g) : Bool :=
  decide ((stock u).finiteChoice (st u) (fun j => σ (u,j))≠some (stock u).terminal)

theorem not_terminal_false (stock : NativePort v g→ColorStock c) (st : NativePort v g→VacancyState)
    (σ : ColorAddress (NativePort v g) c→Bool) (u : NativePort v g) :
    notTerminal stock st σ u=false ↔
      (stock u).finiteChoice (st u) (fun j => σ (u,j))=some (stock u).terminal := by
  simp [notTerminal]

theorem not_terminal_when_occupied (stock : NativePort v g→ColorStock c) (st : NativePort v g→VacancyState)
    (σ : ColorAddress (NativePort v g) c→Bool) (u : NativePort v g) (h : (st u).vacant=false) :
    notTerminal stock st σ u=true := by
  by_cases e : notTerminal stock st σ u=true
  · exact e
  · have e' : notTerminal stock st σ u=false := by cases k : notTerminal stock st σ u <;> simp_all
    have g := (not_terminal_false stock st σ u).mp e'
    have z := ColorStock.occupied_tag_zero (stock u) (st u) (stock u).terminal (fun j => σ (u,j)) h
    simp only [ColorStock.finiteTag,g,decide_true,indicator,ite_true] at z
    exact False.elim ((by decide : (1:Rat)≠0) z)

theorem NativeAnchorPaint.slot_zero_terminal (P : NativeAnchorPaint v g c) (C : P.PrivateInk)
    (st : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool)
    (i : Fin g) (y : Fin v) (eq : notTerminal P.stock st σ (guestSlotPort i y)=false) :
    (P.tags st σ).slot i y=0 := by
  have w := (not_terminal_false ..).mp eq
  have a : ¬some (P.stock (guestSlotPort i y)).terminal=some P.slotColor :=
    fun e=>C.slot _ _ (Option.some.inj e).symm
  simp only [NativeAnchorPaint.tags,colorTapeTag,ColorStock.finiteTag,w,a,decide_false,indicator,
    Bool.false_eq_true,ite_false,Rat.mul_zero,ite_self]

theorem NativeAnchorPaint.edge_zero_terminal (P : NativeAnchorPaint v g c) (C : P.PrivateInk)
    (st : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool)
    (x y : Fin v) (ne : x≠y)
    (eq : notTerminal P.stock st σ (physicalPort (Edge.ofDistinct x y ne))=false) :
    (P.tags st σ).direct x y=0 := by
  let e := Edge.ofDistinct x y ne
  have w : (P.stock (physicalPort e)).finiteChoice (st (physicalPort e)) (fun j => σ (physicalPort e,j)) =
      some (P.stock (physicalPort e)).terminal := (not_terminal_false ..).mp eq
  have a : ¬some (P.stock (physicalPort e)).terminal=some P.directColor :=
    fun h=>C.edge _ (Option.some.inj h).symm
  simp only [NativeAnchorPaint.tags,dite_eq_left ne]
  change (if P.staticEdge e then P.directScale e*
    (P.stock (physicalPort e)).finiteTag (st (physicalPort e)) P.directColor
      (fun a=>σ (physicalPort e,a)) else 0)=0
  simp only [ColorStock.finiteTag,w,a,decide_false,indicator,Bool.false_eq_true,ite_false,Rat.mul_zero,ite_self]

theorem ActualHubAllocation.away_terminal {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
    (A : ActualHubAllocation H M) (B : NativeBank v g) (names : B.named (rosterHome H))
    (n d : Nat) (keep : NativePort v g→Bool) (ω : PlanAddress (B.prepared n keep).colored.length→Bool)
    (stock : NativePort v g→ColorStock c) (σ : ColorAddress (NativePort v g) c→Bool)
    (chosen : ∀ h j,∃ q∈nativeHubSelectedCopies B n d keep ω h.val,
      A.assigned h j=B.fiberName (rosterHome H) names n keep q) :
    A.Kept (notTerminal stock (fun a => B.portState n d keep a ω) σ) := by
  have one (h : {h : HubPlacement v g // h∈H}) (j : Fin h.val.pins) :
      (B.portState n d keep (physicalPort (A.assigned h j).edge) ω).vacant=false ∧
        (B.portState n d keep (guestSlotPort (A.assigned h j).guest (A.assigned h j).tip) ω).vacant=false := by
    obtain ⟨q,hit,eq⟩ := chosen h j
    let p := B.fiberName (rosterHome H) names n keep q
    have e := B.fiber_name_line (rosterHome H) names n keep q
    have live := (List.mem_filter.mp hit).2
    rw [eq]
    have slot : touch (guestSlotPort p.guest p.tip) (B.prepared n keep).colored[q.val].1 := by
      rw [e,←pin_native_slots]
      exact .inr rfl
    have edge : touch (physicalPort p.edge) (B.prepared n keep).colored[q.val].1 := by
      rw [e,←pin_native_edges]
      exact .inl rfl
    exact ⟨B.vacant_false_of_selected n d keep ω q _ live edge,B.vacant_false_of_selected n d keep ω q _ live slot⟩
  constructor
  · intro i y m
    obtain ⟨h,j,gg,yy⟩ := A.paid_sites_back i y m
    apply not_terminal_when_occupied
    exact gg ▸ yy ▸ (one h j).2
  · intro e m
    obtain ⟨h,_,l⟩ := List.mem_flatMap.mp m
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp l
    exact not_terminal_when_occupied _ _ _ _ (one h j).1

end BHPT.AtomPrep.PinMerge
