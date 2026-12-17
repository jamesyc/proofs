module
public import BHPT.PathCaseAFromP3

@[expose] public section

/-! The pre-draw parity inventory contributes its fixed parent labels;
after the ordinary packing its actual free-slot Boolean mask can be
trimmed. Query concentration does not depend on the later replaced
mask field. Thus no circular request for exact A occupancy before P3. -/
namespace BHPT.PathCase.RawThin.P3Outer
open BHPT.SmallCore BHPT.Coins BHPT.Nibble BHPT.AtomPrep BHPT.AtomPrep.PinMerge
variable {v g c : Nat}
  {L : LeafRoster v g} {excluded : Fin v→Fin v→Bool}
  {Q : List (RawQuery v g)} {P : BulkPaint v g c} {X : List (P3Read v g c)}
  {δ p ρ : Rat} {s : Fin g→Rat} {k : BulkKeep v g}

/-- Only the immutable leaf ID, guest and parent are read by the
raw inbound estimator. The later exact trim cannot change it. -/
theorem change_allowed (mask : Fin g→Fin v→Bool)
    (h : P3Outer L excluded Q P X δ p ρ s k) :
    P3Outer { L with allowed := mask } excluded Q P X δ p ρ s k :=
  h

theorem raw_inbound (h : P3Outer L excluded Q P X δ p ρ s k) (y : Fin v) :
    Box (((ParityRaw.hits L excluded (raw h.tape) y).length:Rat)*(v:Rat)⁻¹-
      ParityRaw.forecast L excluded p s y) δ :=
  (Classical.choose_spec h).2.2.2.1 y

theorem B_rows_trimmed {L' : LeafRoster v g} {H : Graph v} {pnd : List (Fin v×Fin v)} {PC f : Nat}
    (R : LeafRoster.BReceipt (L:=L') (H:=H) pnd PC f)
    (h : P3Outer L excluded Q P X δ p ρ s k) (v0 : 0<v) (r u GC : Nat)
    (ea : ∀ x,edits (List.finRange v) (AdjBit (rawGraph (raw h.tape)) x) (AdjBit H x)≤r)
    (sa : ∀ i,edits (List.finRange v) (rawAllowed (raw h.tape) i) (L'.allowed i)≤u)
    (gc : ∀ i,L'.guestCount i≤GC) (S : RawStar v g) (S0 : RawQuery.neighbors S∈Q) :
    let debit := S.centers.length*(r+(PC+f+1))+S.flags.length*(u+GC)
    (S.forecast p s-δ)*(v:Rat)-(debit:Rat)≤(S.physicalCount R.residual R.free:Rat) ∧
    (S.physicalCount R.residual R.free:Rat)≤(S.forecast p s+δ)*(v:Rat)+(debit:Rat) :=
  S.from_receipt R (raw h.tape) s p δ v0 r u GC ea sa gc (raw_query (.neighbors S) S0 h)

theorem B_columns_trimmed {L' : LeafRoster v g} {H : Graph v} {pnd : List (Fin v×Fin v)} {PC f : Nat}
    (R : LeafRoster.BReceipt (L:=L') (H:=H) pnd PC f)
    (h : P3Outer L excluded Q P X δ p ρ s k) (v0 : 0<v) (u : Nat)
    (S : RawColumn v g)
    (sa : ∀ x,edits S.rows (fun i => rawAllowed (raw h.tape) i x) (fun i => L'.allowed i x)≤u)
    (S0 : RawQuery.column S∈Q) :
    let debit := S.flags.length*(u+(PC+f+1))
    (S.forecast s-δ)*(v:Rat)-(debit:Rat)≤(S.physicalCount R.free:Rat) ∧
    (S.physicalCount R.free:Rat)≤(S.forecast s+δ)*(v:Rat)+(debit:Rat) :=
  S.from_receipt R (raw h.tape) s δ v0 u (PC+f+1) sa R.head_degree (raw_query (.column S) S0 h)

end BHPT.PathCase.RawThin.P3Outer
