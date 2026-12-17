module
public import BHPT.PathCaseMultiplicityStageB
public import BHPT.PathCaseMultiplicityCaps
public import BHPT.AtomDecompRegistry
public import BHPT.PathCaseP2CanonicalSpurs

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary
variable {v g j c : Nat} {F : Fin j→AtomTemplate v g} {P : BulkPaint v g c}

theorem BulkProgram.actual_endpoint_source
    (A : BulkProgram F P) (st : BulkStatus v g) (σ : BulkTape v g c)
    (U : List (AtomChoice F)) (W : State (atomChoiceHypergraph (A.live st σ))) (M : Nat)
    (R : BulkReceipt (A.live st σ) U W M)
    (a : Fin j) (x : Fin (F a).free) (y : Fin v) (placed : (R.paid.pick a).atFree x=y) :
    (∃ e∈W.matching,e∈A.endpointCandidates st σ a x y) ∨
      (∃ t∈R.repair.paid,t.1=a ∧ y∈t.2.slots) := by
  have h := R.paid.pick_mem a
  rw [R.exactChoices,List.mem_append] at h
  rcases h with h|h
  · obtain ⟨e,he,eq⟩ := List.mem_map.mp h
    refine .inl ⟨e,he,List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩⟩
    have e' : (A.live st σ).get e=⟨a,R.paid.pick a⟩ := eq
    change endpointHit a x y ((A.live st σ).get e)=true
    rw [e']
    simpa [endpointHit] using placed
  · exact .inr ⟨⟨a,R.paid.pick a⟩,h,rfl,List.mem_map.mpr ⟨x,List.mem_finRange _,placed⟩⟩

end BHPT.AtomPrep.PinMerge

namespace BHPT.AtomPrep.Parity.Program
open Coins Nibble Binary PathCase Decomp
variable {g K w l v b : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l v) {J : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans J) (high : 2≤baseCut w K v) (ok : ∀ i,(S.plans i).Allowed (C i))
    (I : S.D.Installed (hostOrder b))
    (R : (S.trim C high ok).body.Expansion)
    (Q : PaidOrdinaryAtoms (R.table I.label I.slotOK I.edgeOK))

noncomputable def actualSortedTip (a : Tip C) :=
  let t := S.locator C high ok a
  (R.origin t.1).up t.2

theorem crop_tip_on_exact_sorted_exterior (a : Tip C) :
    let D := S.trim C high ok
    let E := D.exterior I (R.pay Q) C (fun _ _=>Iff.rfl) (D.untouched I (R.pay Q))
    E.image (site C a).1 (site C a).2 =
      (Q.pick (S.locator C high ok a).1).atFree (S.actualSortedTip C high ok R a) := by
  let D := S.trim C high ok
  let z := S.locator C high ok a
  have valEq := D.at_ordinary I (R.pay Q) (S.located C high ok a)
  change D.image I (R.pay Q) (site C a).1 (site C a).2= D.value I (R.pay Q) z at valEq
  change D.image I (R.pay Q) (site C a).1 (site C a).2 = (Q.pick z.1).atFree ((R.origin z.1).up z.2)
  exact valEq.trans (R.actual Q z.1 z.2)

end BHPT.AtomPrep.Parity.Program
