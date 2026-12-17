module
public import BHPT.PathCaseAPredrawParents

@[expose] public section

/-! A genuinely installed ordinary/backup receipt, on the chosen P3
tape, provides both deterministic A guard caps. No kept-bit premise is
restated for any individual new edge or slot. -/
namespace BHPT.AtomPrep.AtomDecomposition.Trim
open BHPT.SmallCore BHPT.PathCase BHPT.Coins BHPT.Nibble BHPT.AtomPrep.PinMerge
variable {v g c K M : Nat} {F : Family g} {D : AtomDecomposition F K}
  (C : D.Trim) (I : D.Installed v)
  {P : BulkPaint v g c} {ink : BulkInk c}
  {A B : BulkProgram (C.templates I) P}
  {st : BulkStatus v g} {σ : BulkTape v g c}
  {Q' : State (atomChoiceHypergraph (A.live st σ))}
  (R : BulkReceipt (A.live st σ) (B.live st σ) Q' M)
  {L : LeafRoster v g} {excluded : Fin v→Fin v→Bool}
  {Q : List (RawQuery v g)} {X : List (RawThin.P3Read v g c)}
  {δ p ρ : Rat} {s : Fin g→Rat} {k : BulkKeep v g}
  (h : RawThin.P3Outer L excluded Q P X δ p ρ s k)

theorem raw_source_guards (colors : P.PrivateInk ink) (ordinary : A.Inked ink false)
    (backup : B.Inked ink true) (bits : ∀ u,(st u).protectedBit= !(k u)) :
    (∀ i x,¬(C.cuts i).out x →
      (rawAllowed (RawThin.raw h.tape) i (C.image I R.paid i x) &&
        allowOutsideAnchors I i (C.image I R.paid i x))=false) ∧
    (∀ x,edgeIncidence x (Remove (rawGraph (RawThin.raw h.tape)) (C.residual I R.paid))≤
      edgeIncidence x (I.receipts.map AtomPriorReceipt.paid)) := by
  constructor
  · apply C.allowed_ordinary I R.paid h.tape
    intro z hz
    rw [h.selected]
    exact R.guarded_slot colors ordinary backup bits hz
  · intro x
    apply C.lost_raw_edge_cap I R.paid h.tape _ x
    intro e he
    rw [h.selected]
    exact R.guarded_edge colors ordinary backup bits he

/-- One actual A witness: trimmed true old positions are avoided;
its two mask debits and the original raw-edge debit refer to the same
exterior that consumes the ordinary and backup payments. -/
theorem A_masks_from_receipt
    (colors : P.PrivateInk ink) (ordinary : A.Inked ink false)
    (backup : B.Inked ink true) (bits : ∀ u,(st u).protectedBit= !(k u))
    (v0 : 0<v) (queries : ∀ i,RawQuery.neighbors (RawStar.room i [] List.nodup_nil)∈Q)
    (goal : Fin g→Nat) (minStock rowCap colCap guardRow guardCol : Nat)
    (guardR : ∀ i,(D i).anchors.length≤guardRow)
    (guardC : ∀ x,(anchorOwners I x).length≤guardCol)
    (low : ∀ i,minStock≤goal i)
    (lower : ∀ i,((goal i+guardRow:Nat):Rat)≤(s i-δ)*(v:Rat))
    (upper : ∀ i,(s i+δ)*(v:Rat)≤((goal i+rowCap:Nat):Rat))
    (money : g*rowCap<(minStock+1)*colCap) :
    ∃ free : Fin g→Fin v→Bool,
      (∀ i,(List.finRange v).countP (free i)=goal i) ∧
      (∀ i x,¬(C.cuts i).out x→free i (C.image I R.paid i x)=false) ∧
      (∀ i,edits (List.finRange v) (rawAllowed (RawThin.raw h.tape) i) (free i)≤guardRow+rowCap) ∧
      (∀ x,edits (List.finRange g) (fun i => rawAllowed (RawThin.raw h.tape) i x) (fun i => free i x)≤guardCol+colCap) ∧
      ∀ x,edgeIncidence x (Remove (rawGraph (RawThin.raw h.tape)) (C.residual I R.paid))≤
        edgeIncidence x (I.receipts.map AtomPriorReceipt.paid) := by
  have shield := C.raw_source_guards I R h colors ordinary backup bits
  obtain ⟨free,exact,source,row,col⟩ := h.trim_actual_A v0 queries goal minStock rowCap colCap
    guardRow guardCol (allowOutsideAnchors I)
    (fun i => Nat.le_trans (raw_guard_row I h.tape i) (guardR i))
    (fun x => Nat.le_trans (raw_guard_column I h.tape x) (guardC x))
    low lower upper money
  refine ⟨free,exact,?_,row,col,shield.2⟩
  intro i x hx
  apply Bool.eq_false_iff.mpr
  intro th
  have e := Bool.and_eq_true_iff.mpr (source i (C.image I R.paid i x) th)
  exact Bool.false_ne_true ((shield.1 i x hx).symm.trans e)

end BHPT.AtomPrep.AtomDecomposition.Trim
