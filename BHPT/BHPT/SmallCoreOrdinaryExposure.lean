module
public import BHPT.SmallCoreOrdinaryRows
public import BHPT.SmallCoreForestSelect

@[expose] public section

/-! Transfer actual finite forest exposure, not an abstract successful
matching, to protected ordinary row completion. Exposes the scalar
tail budget separately from the deterministic source/host interface. -/
namespace BHPT.SmallCore
open SlotJoin

namespace OrdinarySlots
variable {G : Tree} {K r : Nat} (S : OrdinarySlots G K r)

structure ForestTrace (H : Graph w) (R : List (Edge w)) (L : List (Fin G.order))
    (miss : Fin w → List (Fin w)) (j : Nat) (trace : List (Fin w)) where
  place : PartialEmbedding G.graph H S.outside
  exactTrace : L.map place.image=trace
  hostApart : ∀ x∈S.outside,∀ e∈R,¬endpoint e (place.image x)
  noOtherMiss : ∀ x∈S.outside,∀ y∈vertices R,¬H.Adj y (place.image x) → x∈L
  exactMiss : ∀ y∈vertices R,∀ x∈L,¬H.Adj y (place.image x) ↔ place.image x∈miss y
  localCap : ∀ x∈L,(targets place R x).length≤j

noncomputable def twoHits (L : List (Fin G.order)) (C : List (Edge G.order))
    (miss : Fin w → List (Fin w)) (trace : List (Fin w)) (edge : Edge w) : Nat :=
  let W := L.map (contactCount G (vertices C))
  ForestRun.weightedHits (miss edge.low) W trace+ForestRun.weightedHits (miss edge.high) W trace

theorem ForestTrace.exact_hits {H : Graph w} {R : List (Edge w)} {L : List (Fin G.order)}
    {miss : Fin w → List (Fin w)} {j : Nat} {trace : List (Fin w)}
    (B : S.ForestTrace H R L miss j trace)
    (C : List (Edge G.order)) (e : Edge w) (he : e∈R) :
    badContactMass G C L (badAt B.place e.low)+badContactMass G C L (badAt B.place e.high)=
      twoHits L C miss trace e := by
  have hl : e.low∈vertices R := mem_vertices.mpr ⟨e,he,.inl rfl⟩
  have hh : e.high∈vertices R := mem_vertices.mpr ⟨e,he,.inr rfl⟩
  unfold twoHits
  rw [contact_mass_of_trace G C L B.place.image (miss e.low) _
    (fun x hx => badAt_spec.trans (B.exactMiss _ hl x hx)), B.exactTrace,
    contact_mass_of_trace G C L B.place.image (miss e.high) _
    (fun x hx => badAt_spec.trans (B.exactMiss _ hh x hx)), B.exactTrace]

private theorem sum_indicator (L : List α) (p : α→Bool) :
    (L.map fun e => Coins.indicator (p e)).sum=((L.filter p).length:Rat) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
    cases p e
    · simp [Coins.indicator,Rat.zero_add]
    · simp [Coins.indicator,Rat.add_comm]

/- The two tests use one and the same physically reachable placement.
The easy rows and protected bad rows are separated only after drawing.
No requirement that the two tests be independent is imposed. -/
/-- Any certified physical receipt for the selected trace can be reused. -/
theorem use_selected {H : Graph w} {R : List (Edge w)} {forest : List (Fin G.order)}
    {miss : Fin w→List (Fin w)} {run : ForestRun w forest.length} {j : Nat}
    (select : ∃ tr,run.Reached tr ∧ ∀ A : S.ForestTrace H R forest miss j tr,Nonempty (S.Installed A.place R))
    (real : ∀ tr,run.Reached tr → Nonempty (S.ForestTrace H R forest miss j tr)) :
    ∃ tr,run.Reached tr ∧ ∃ A : S.ForestTrace H R forest miss j tr,Nonempty (S.Installed A.place R) := by
  obtain ⟨tr,legal,all⟩ := select
  obtain ⟨A⟩ := real tr legal
  exact ⟨tr,legal,A,all A⟩

theorem select_forest_exposure {H : Graph w} (R : List (Edge w)) (same : R.length=r)
    (rn : R.Nodup) (matching : physicalMatching R) (available : R⊆H.edges)
    (forest : List (Fin G.order)) (fn : forest.Nodup)
    (anchor : Fin G.order) (miss : Fin w→List (Fin w))
    (run : ForestRun w forest.length) (j d B U : Nat) (dl : (2*K)*j≤d)
    (margin : 2*d+B < R.length)
    (reserve : B+U≤(anchorSlots G S.slots anchor).length)

    (price :
      (R.map (fun e => run.mean (fun tr =>
        Coins.indicator (decide (U < twoHits forest (anchorSlots G S.slots anchor) miss tr e))))).sum+
      (R.map (fun e => run.mean (fun tr =>
        Coins.indicator (decide (d < twoHits forest S.slots miss tr e))))).sum/((B+1 : Nat):Rat)<1) :
    ∃ tr,run.Reached tr ∧ ∀ A : S.ForestTrace H R forest miss j tr,Nonempty (S.Installed A.place R) := by
  let P := anchorSlots G S.slots anchor
  change B+U≤P.length at reserve
  let hard (e : Edge w) (tr : List (Fin w)) := decide (U < twoHits forest P miss tr e)
  let ord (e : Edge w) (tr : List (Fin w)) := decide (d < twoHits forest S.slots miss tr e)
  have positive : 0<((B+1 : Nat):Rat) := Rat.natCast_pos.mpr (by omega)
  obtain ⟨tr,legal,hardOK,few⟩ := run.exists_few_bad R R hard ord ((B+1 : Nat):Rat) positive price
  let bad := R.filter fun e => ord e tr
  have leB : bad.length≤B := by
    rw [sum_indicator] at few
    exact Nat.le_of_lt_succ (Rat.natCast_lt_natCast.mp few)
  have bsub : bad⊆R := fun _ h => (List.mem_filter.mp h).1
  refine ⟨tr,legal,fun A => ?_⟩
  refine S.from_actual_contacts A.place R bad same rn (rn.filter _) bsub matching
    available A.hostApart anchor forest fn A.noOtherMiss j d A.localCap dl (.inr (by omega)) ?_ ?_
  · intro e he
    have good := of_decide_eq_false (hardOK e (bsub he))
    have h : twoHits forest P miss tr e≤U := Nat.le_of_not_gt good
    have cap : bad.length+twoHits forest P miss tr e≤P.length := by omega
    have actual := A.exact_hits S P e (bsub he)
    change bad.length+badContactMass G P forest (badAt A.place e.low)+
      badContactMass G P forest (badAt A.place e.high)≤P.length
    omega
  · intro e he hNot
    have good : ord e tr=false := by
      cases h : ord e tr
      · rfl
      · exact (hNot (List.mem_filter.mpr ⟨he,h⟩)).elim
    have h : twoHits forest S.slots miss tr e≤d := Nat.le_of_not_gt (of_decide_eq_false good)
    rw [A.exact_hits S S.slots e he]
    exact h


theorem from_forest_exposure {H : Graph w} (R : List (Edge w)) (same : R.length=r)
    (rn : R.Nodup) (matching : physicalMatching R) (available : R⊆H.edges)
    (forest : List (Fin G.order)) (fn : forest.Nodup)
    (anchor : Fin G.order) (miss : Fin w→List (Fin w))
    (run : ForestRun w forest.length) (j d B U : Nat) (dl : (2*K)*j≤d)
    (margin : 2*d+B < R.length)
    (reserve : B+U≤(anchorSlots G S.slots anchor).length)
    (real : ∀ tr,run.Reached tr → Nonempty (S.ForestTrace H R forest miss j tr))
    (price :
      (R.map (fun e => run.mean (fun tr =>
        Coins.indicator (decide (U < twoHits forest (anchorSlots G S.slots anchor) miss tr e))))).sum+
      (R.map (fun e => run.mean (fun tr =>
        Coins.indicator (decide (d < twoHits forest S.slots miss tr e))))).sum/((B+1 : Nat):Rat)<1) :
    ∃ tr,run.Reached tr ∧ ∃ A : S.ForestTrace H R forest miss j tr,Nonempty (S.Installed A.place R) := by
  exact S.use_selected (S.select_forest_exposure R same rn matching available forest fn anchor
    miss run j d B U dl margin reserve price) real

end OrdinarySlots
end BHPT.SmallCore
