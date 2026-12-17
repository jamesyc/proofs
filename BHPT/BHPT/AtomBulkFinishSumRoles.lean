module
public import BHPT.AtomBulkFinishResources

@[expose] public section

/-! # Splitting the normalized row ledger into physical roles

All sums below concern the actual positive candidate sublist used by
the matching theorem.  In particular, the normalization is by the
operational stock of the candidate's own job.  The same identities
with a restricted set of free roles apply to terminal marked rows.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern
variable {v g c j : Nat} {S : AtomTemplate v g} {P : BulkPaint v g c}
  {F : Fin j→AtomTemplate v g}
variable (st : BulkStatus v g) (σ : BulkTape v g c)

namespace BulkMenu
variable (J : BulkMenu S P)

noncomputable def applyTo (f : AtomRealization S→Rat) :=
  ((allAtomRealizations S).map fun R => (J.realWeight st σ R.tuple/J.stock st σ)*f R).sum

theorem apply_sum {α : Type} (L : List α) (f : α→AtomRealization S→Rat) :
    J.applyTo st σ (fun R => (L.map fun a => f a R).sum) =
      (L.map fun a => J.applyTo st σ (f a)).sum := by
  let k := fun (R : AtomRealization S) a => (J.realWeight st σ R.tuple/J.stock st σ)*f a R
  have u (R : AtomRealization S) :=
    rat_sum_map_scale L (fun a => f a R) (J.realWeight st σ R.tuple/J.stock st σ)
  unfold applyTo
  rw [List.map_congr_left (fun R _ => (u R).symm)]
  exact rat_sum_map_swap (allAtomRealizations S) L k

theorem apply_zero : J.applyTo st σ (fun _ => 0) = 0 := by
  simp only [applyTo,Rat.mul_zero,rat_sum_const]

theorem apply_add (f g : AtomRealization S→Rat) :
    J.applyTo st σ (fun R => f R+g R)=J.applyTo st σ f+J.applyTo st σ g := by
  simp only [applyTo,Rat.mul_add,rat_sum_map_add]

theorem apply_pattern (b : BulkPattern v) :
    J.applyTo st σ (fun R => indicator (fits b R.tuple))=J.probability st σ b := by
  unfold applyTo probability withPattern
  rw [Rat.div_def,Rat.mul_comm _ (J.stock st σ)⁻¹,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro R _
  rw [Rat.div_def]
  grind

noncomputable def role (x : Fin S.free) (y : Fin v) : Rat :=
  J.probability st σ (single S.free x.val y)

noncomputable def arc (e : LocalEdge S) (y z : Fin v) : Rat :=
  match edgeWord S e y z with
  | none => 0
  | some H => J.probability st σ H

theorem apply_arc (e : LocalEdge S) (y z : Fin v) :
    J.applyTo st σ (fun R => patternScore (edgeWord S e y z) R.tuple)=J.arc st σ e y z := by
  unfold arc
  cases q : edgeWord S e y z with
  | none => exact J.apply_zero st σ
  | some H => exact J.apply_pattern st σ H

noncomputable def atSlot (i : Fin g) (y : Fin v) : Rat :=
  ((List.finRange S.free).map fun x => if S.guest=i then J.role st σ x y else 0).sum

noncomputable def atPhysical (b : Edge v) : Rat :=
  (S.graph.edges.map fun e => J.arc st σ e b.low b.high+J.arc st σ e b.high b.low).sum

theorem apply_slot (i : Fin g) (y : Fin v) :
    J.applyTo st σ (fun R => if S.guest=i ∧ y∈R.slots then 1 else 0)=J.atSlot st σ i y := by
  have e := funext (fun R : AtomRealization S => (slot_sum R i y).symm)
  rw [e,J.apply_sum st σ (List.finRange S.free)
    (fun x R => if S.guest=i then indicator (fits (single S.free x.val y) R.tuple) else 0)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  by_cases h : S.guest=i
  · simp only [h,ite_true]
    exact J.apply_pattern st σ _
  · simp only [h,ite_false]
    exact J.apply_zero st σ

theorem apply_physical (b : Edge v) :
    J.applyTo st σ (fun R => if b∈R.edges then 1 else 0)=J.atPhysical st σ b := by
  have e := funext (fun R : AtomRealization S => (edge_sum R J.incident b).symm)
  rw [e,J.apply_sum st σ S.graph.edges (fun t R =>
    patternScore (edgeWord S t b.low b.high) R.tuple +
      patternScore (edgeWord S t b.high b.low) R.tuple)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [J.apply_add st σ (fun R => patternScore (edgeWord S t b.low b.high) R.tuple)
    (fun R => patternScore (edgeWord S t b.high b.low) R.tuple),J.apply_arc,J.apply_arc]

end BulkMenu

namespace BulkProgram
variable (A : BulkProgram F P)

noncomputable abbrev normalized := normalizedAtomWeight (A.live st σ) (A.val st σ)

noncomputable def observed (f : AtomChoice F→Rat) :=
  ((List.finRange (A.live st σ).length).map fun k =>
    A.normalized st σ k * f (A.live st σ)[k.val]).sum

theorem over_jobs (f : AtomChoice F→Rat) :
    A.observed st σ f =
      ((List.finRange j).map fun a => (A.menu a).applyTo st σ (fun R => f ⟨a,R⟩)).sum := by
  let w := fun z : AtomChoice F => A.weight st σ z/(A.menu z.1).stock st σ*f z
  have fin : (List.finRange (A.live st σ).length).map
      (fun k => (A.live st σ)[k.val])=A.live st σ := by
    rw [List.finRange,List.map_ofFn]
    exact List.ofFn_getElem
  have first : A.observed st σ f=((A.live st σ).map w).sum := by
    have m := congrArg (List.map w) fin
    rw [List.map_map] at m
    rw [←m]
    apply congrArg List.sum
    apply List.map_congr_left
    intro k _
    dsimp only [Function.comp_def,normalized,normalizedAtomWeight]
    rw [A.live_raw]
    rfl
  rw [first,live,sum_filter_as_ite]
  have second :
      ((nativeAtomChoices F).map fun z =>
        if decide (0<A.weight st σ z) then w z else 0).sum = ((nativeAtomChoices F).map w).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro z _
    by_cases h : 0<A.weight st σ z
    · rw [ite_eq_left (decide_eq_true h)]
    · have p : 0≤A.weight st σ z := ((A.menu z.1).realWeight_bounds st σ _).1
      have e : A.weight st σ z=0 := by grind
      simp [w,e,Rat.div_def,Rat.zero_mul]
  rw [second,nativeAtomChoices,bulk_sum_flat]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [List.map_map]
  rfl

theorem remaining (u : BulkSite v g j) (f : AtomChoice F→Rat)
    (test : ∀ z,f z = if u∈z.2.footprint z.1 then 1 else 0) :
    rowStock (initial (atomChoiceHypergraph (A.live st σ))) u (A.normalized st σ)=
      A.observed st σ f := by
  rw [rowStock,tracked_initial_support,sum_filter_as_ite]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  rw [test]
  change (if decide (u∈(A.live st σ)[k.val].2.footprint (A.live st σ)[k.val].1) then
     A.normalized st σ k else 0) = _
  simp only [decide_eq_true_eq]
  split <;> simp only [Rat.mul_one,Rat.mul_zero]

theorem slot_ledger (i : Fin g) (y : Fin v) :
    rowStock (initial (atomChoiceHypergraph (A.live st σ))) (freeSlotToken j i y)
        (A.normalized st σ)=
      ((List.finRange j).map fun a => (A.menu a).atSlot st σ i y).sum := by
  rw [A.remaining st σ _ (fun z => if (F z.1).guest=i ∧ y∈z.2.slots then 1 else 0)
      (fun z => by simp only [z.2.exact_guest_slot]),
    A.over_jobs]
  exact congrArg List.sum (List.map_congr_left fun a _ => (A.menu a).apply_slot st σ i y)

theorem edge_ledger (b : Edge v) :
    rowStock (initial (atomChoiceHypergraph (A.live st σ))) (physicalToken j b)
        (A.normalized st σ)=
      ((List.finRange j).map fun a => (A.menu a).atPhysical st σ b).sum := by
  rw [A.remaining st σ _ (fun z => if b∈z.2.edges then 1 else 0)
      (fun z => by simp only [z.2.exact_physical]),
    A.over_jobs]
  exact congrArg List.sum (List.map_congr_left fun a _ => (A.menu a).apply_physical st σ b)

theorem marked_ledger (m : BulkMark F) (i : Fin g) (y : Fin v) :
    A.observed st σ (markedSlot m i y)=
      ((List.finRange j).map fun a => ((List.finRange (F a).free).map fun x =>
        if (F a).guest=i ∧ m a x=true then (A.menu a).role st σ x y else 0).sum).sum := by
  rw [A.over_jobs]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  let J := A.menu a
  have e := funext (fun R : AtomRealization (F a) => (marked_sum a R m i y).symm)
  rw [e,J.apply_sum st σ (List.finRange (F a).free) (fun x R =>
    if (F a).guest=i ∧ m a x=true then indicator (fits (single (F a).free x.val y) R.tuple) else 0)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  by_cases h : (F a).guest=i ∧ m a x=true
  · simp only [h]
    exact J.apply_pattern st σ _
  · simp only [h,ite_false]
    exact J.apply_zero st σ

/-- Only real slot and physical inequalities are needed. The jobs
have exactly unit weight; any unused encoding of a token costs zero. -/
theorem capacity
    (positive : ∀ a,0<(A.menu a).stock st σ)
    (slots : ∀ i y,((List.finRange j).map fun a =>
      (A.menu a).atSlot st σ i y).sum≤1)
    (physical : ∀ b,((List.finRange j).map fun a =>
      (A.menu a).atPhysical st σ b).sum≤1)
    (x : BulkSite v g j) :
    rowStock (initial (atomChoiceHypergraph (A.live st σ))) x
      (normalizedAtomWeight (A.live st σ) (A.val st σ))≤1 := by
  by_cases hit : ∃ k,bulkUses (A.live st σ) x k
  · obtain ⟨k,h⟩ := hit
    rcases bulkKind_of_uses h with ⟨a,rfl⟩|⟨i,y,rfl⟩|⟨e,rfl⟩
    · have paid (a : Fin j) : 0<atomRawMass (A.live st σ) a (A.val st σ) := by
        rw [A.live_raw];exact positive a
      rw [normalized_atom_stock _ _ paid]
      exact Rat.le_refl
    · have q := slots i y
      rw [←A.slot_ledger st σ i y] at q
      exact q
    · have q := physical e
      rw [←A.edge_ledger st σ e] at q
      exact q
  · rw [bulk_stock_fibre]
    change eventMass (List.finRange (A.live st σ).length) (A.normalized st σ)
      (bulkUses (A.live st σ) x)≤1
    rw [bulk_event_zero _ _ _ (fun k _ h => hit ⟨k,h⟩)]
    decide

end BulkProgram
end BHPT.AtomPrep.PinMerge
