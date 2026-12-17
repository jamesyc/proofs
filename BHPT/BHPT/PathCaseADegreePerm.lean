module
public import BHPT.PathCaseADegreeClose

@[expose] public section

/-! Single final degree bill for the actual P1+P3 proof interface.
The caller supplies labels/casts identifying the already measured
ordinary receipt with the physical payment, not a second event. -/
namespace BHPT.AtomPrep.AtomDecomposition.Trim
open BHPT.Coins BHPT.Nibble BHPT.AtomPrep.PinMerge BHPT.SmallCore BHPT.PathCase BHPT.TerminalMoments
variable {v g K r c n C₀ : Nat} {F : Family g} {D : AtomDecomposition F K}
  (C : D.Trim) (I : D.Installed v) (W : PaidOrdinaryAtoms (C.templates I))
  {R : C.body.Expansion}
  {H : List (HubPlacement v g)} {δ M : Rat}
  {L : LeafRoster v g} {excluded : Fin v→Fin v→Bool} {Q : List (RawQuery v g)}
  {Paint : BulkPaint v g c} {X : List (RawThin.P3Read v g c)}
  {ε p ρ : Rat} {s : Fin g→Rat} {k : BulkKeep v g}

theorem p1_same_tape_degree_perm
    (v0 : 0<v) (book : RosterJointBook H n C₀ δ M (rosterLoadProfile H n v0))
    (P : PTilt.Input v) (spine : P.spine=book.pathSpine)
    (mass : P.normal+P.pathMass+P.endMass=(rosterLoadProfile H n v0).stock)
    (order : v=2*n+1) (n0 : 0<n) (δ0 : 0≤δ) (a : Rat) (a0 : 0≤a)
    (h : RawThin.P3Outer L excluded Q Paint X ε p ρ s k)
    (rawRate : p=P.pathMass-2*a) (p0 : 0≤p ∧ p≤1) (s0 : ∀ i,0≤s i ∧ s i≤1)
    (B : BulkBoard R v c) (Y : B.Changes) {keep tests η}
    (T : B.Built Y keep (B.withDegrees tests) η)
    (y : Fin v) (yr : RawQuery.neighbors (RawStar.degree y)∈Q)
    (same : ((R.pay T.paid).choices.flatMap AtomChoice.edges).Perm
      (W.choices.flatMap AtomChoice.edges))
    (pinFee geometryFee paintFee : Rat) (cap : Nat)
    (pin : idealPinDegree H book.pin.O y-pinFee≤
      (edgeIncidence y (I.receipts.map AtomPriorReceipt.paid):Rat))
    (geometry : offDegree (p1Joint (book.law none) P) y-geometryFee≤
      (B.pathOrdinaryNominal Y y+B.sourcePlan (fun _=>1) y)/(v:Rat))
    (paint : (B.pathOrdinaryNominal Y y+B.sourcePlan (fun _=>1) y)/(v:Rat)-paintFee≤
      (B.contacts y:Rat)+B.pathDegreePrice Y y)
    (room : 16≤a*(v:Rat)) (rawSmall : ε≤a/8)
    (pinSmall : pinFee≤a*(v:Rat)/8) (colorSmall : geometryFee+paintFee≤a*(v:Rat)/8)
    (paidSmall : η*(v:Rat)≤a*(v:Rat)/8) (capOk : 3*a*(v:Rat)≤(cap:Rat)) :
    (C.residual I W).degree y≤(rawGraph (RawThin.raw h.tape)).degree y+cap := by
  have paid := B.measured_path_incidence Y T y
  have eq : edgeIncidence y ((R.pay T.paid).choices.flatMap AtomChoice.edges)=
      edgeIncidence y (W.choices.flatMap AtomChoice.edges) := by
    unfold edgeIncidence
    exact (same.filter _).length_eq
  rw [eq] at paid
  have color : offDegree (p1Joint (book.law none) P) y-(geometryFee+paintFee)≤
      (B.contacts y:Rat)+B.pathDegreePrice Y y := by grind
  exact C.p1_debit_to_degrees I W v0 book P spine mass order n0 δ0 a a0
    h rawRate p0 s0 y yr pinFee (geometryFee+paintFee) (η*(v:Rat)) cap pin _ color paid
    (three_a_degree_fee v cap a ε pinFee (geometryFee+paintFee) (η*(v:Rat)) a0
      room rawSmall pinSmall colorSmall paidSmall capOk)

end BHPT.AtomPrep.AtomDecomposition.Trim
