module
public import BHPT.PathCaseADegreeRate
public import BHPT.PathCaseAP1Degree
public import BHPT.PathCaseARawDegree

@[expose] public section

/-! Deterministic P3 → physical A degree handoff. The only one-sided
geometry premise left here is the original quoted ordinary row lower
against its P1 ideal; no new degree experiment is selected. -/
namespace BHPT.AtomPrep.AtomDecomposition.Trim
open BHPT.Coins BHPT.Nibble BHPT.AtomPrep.PinMerge BHPT.SmallCore BHPT.PathCase BHPT.TerminalMoments
variable {v g K r c n C₀ : Nat} {F : Family g} {D : AtomDecomposition F K}
  (C : D.Trim) (I : D.Installed v) (W : PaidOrdinaryAtoms (C.templates I))
  {H : List (HubPlacement v g)} {δ M : Rat}
  {L : LeafRoster v g} {excluded : Fin v→Fin v→Bool} {Q : List (RawQuery v g)}
  {Paint : BulkPaint v g c} {X : List (RawThin.P3Read v g c)}
  {ε p ρ : Rat} {s : Fin g→Rat} {k : BulkKeep v g}

theorem p1_debit_to_degrees (v0 : 0<v)
    (book : RosterJointBook H n C₀ δ M (rosterLoadProfile H n v0)) (P : PTilt.Input v)
    (spine : P.spine=book.pathSpine)
    (mass : P.normal+P.pathMass+P.endMass=(rosterLoadProfile H n v0).stock)
    (order : v=2*n+1) (n0 : 0<n) (δ0 : 0≤δ) (a : Rat) (a0 : 0≤a)
    (h : RawThin.P3Outer L excluded Q Paint X ε p ρ s k)
    (rawRate : p=P.pathMass-2*a) (p0 : 0≤p ∧ p≤1) (s0 : ∀ i,0≤s i ∧ s i≤1)
    (y : Fin v) (yr : RawQuery.neighbors (RawStar.degree y)∈Q)
    (pinFee colorFee paidFee : Rat) (cap : Nat)
    (pin : idealPinDegree H book.pin.O y-pinFee≤
      (edgeIncidence y (I.receipts.map AtomPriorReceipt.paid):Rat))
    (quote : Rat)
    (color : offDegree (p1Joint (book.law none) P) y-colorFee≤quote)
    (paid : quote-paidFee≤(edgeIncidence y (W.choices.flatMap AtomChoice.edges):Rat))
    (fits : 2*a*((v-1:Nat):Rat)+1+pinFee+colorFee+paidFee+(ε*(v:Rat)+1)≤(cap:Rat)) :
    (C.residual I W).degree y≤(rawGraph (RawThin.raw h.tape)).degree y+cap := by
  have P1 := p1_ideal_degree v0 book P spine mass order n0 δ0 a a0 y
  have raw := h.measured_raw_degree y v0 p0 s0 yr
  have stock := C.physical_degree_account I W y
  have stockR := congrArg (fun z : Nat => (z:Rat)) stock
  simp only [Rat.natCast_add] at stockR
  have pn := P1.1
  have r := raw.1
  have d : p*(v:Rat)≥((v-1:Nat):Rat)*(P.pathMass-2*a) := by
    rw [←rawRate,Rat.mul_comm ((v-1:Nat):Rat) p]
    exact Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (Nat.sub_le v 1)) p0.1
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_add]
  grind

/-- A concrete safe budget. Four measured debit rates at most a/8,
and N at least 16/a, pay the tilt and the two finite +1 losses
with a single 3aN cap. -/
theorem three_a_degree_fee (v cap : Nat) (a ε pinFee colorFee paidFee : Rat) (a0 : 0≤a)
    (room : 16≤a*(v:Rat)) (raw : ε≤a/8)
    (pin : pinFee≤a*(v:Rat)/8) (color : colorFee≤a*(v:Rat)/8)
    (paid : paidFee≤a*(v:Rat)/8) (budget : 3*a*(v:Rat)≤(cap:Rat)) :
    2*a*((v-1:Nat):Rat)+1+pinFee+colorFee+paidFee+(ε*(v:Rat)+1)≤(cap:Rat) := by
  have r := Rat.mul_le_mul_of_nonneg_right raw (Rat.natCast_nonneg (a:=v))
  have t := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (Nat.sub_le v 1))
    (Rat.mul_nonneg (by decide : (0:Rat)≤2) a0)
  simp only [Rat.div_def] at pin color paid r
  grind

end BHPT.AtomPrep.AtomDecomposition.Trim
