module
public import BHPT.PathCaseAPriorRound
public import BHPT.PathCaseAPriorParameters

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Coins Nibble PinMerge PinColor TerminalMoments
variable {v g c K : Nat} {F : Family g} {U : AtomDecomposition F K}
    (X : U.Scaffold v) {paint : BulkPaint v g c} (O : BulkHubOffer paint X.hub) (M : BulkSelection O)

structure PathPriorCalibration (a C f H B δ e τ : Rat) (Q : Nat) : Prop where
  eps_pos : 0<priorLinkRate a C
  horizon_pos : 0<priorChordHorizon a
  chord : 4000/a≤(priorChordHorizon a:Rat)
  width_pos : 0<priorChordWidth a B
  cap : 3+96*(paint.bank.scale*O.upper)≤(natCeil (3+96*B):Rat)
  tilt : natCeil (3+96*B)*priorChordHorizon a≤priorChordWidth a B
  room : (5*K+1)*(14*priorChordWidth a B+2)*priorChordHorizon a≤v.log2^2
  logs : 16≤v.log2
  inflate : M.ζ*(48*H)≤a/2000
  inflate_le_one : M.ζ≤1
  wideDebt : 3*δ+48*(paint.bank.scale*O.upper)*e≤a/2000
  wideRound : ((X.hub.length:Rat)/(v:Rat))*(24*(Q:Rat))/((2^paint.rounds:Nat):Rat)≤a/2000
  linkThin : 3*δ+f⁻¹*2*(paint.bank.scale*O.upper)*e+
    ((Q:Rat)*f⁻¹)/((2^paint.rounds:Nat):Rat)+M.ζ*(f⁻¹*H)≤priorLinkRate a C/2
  directPrecision : 6*δ+288*C^4*e+48*(C*C*priorLinkRate a C)+τ≤a/800

/-- One common calibration for the original P pin and predecessor
bills, computed before K except for the named logarithmic horizon.
The large dyadic denominator is shared by both readings. -/
theorem path_prior_calibration (a C f H B δ e τ : Rat) (Q k j : Nat)
    (a0 : 0<a) (a1 : a≤1) (C0 : 0≤C) (f0 : 0<f) (H0 : 0≤H) (B0 : 0≤B)
    (b : paint.bank.scale*O.upper≤B)
    (δs : δ≤priorPrecision a C f H B) (e0 : 0≤e) (es : e≤priorPrecision a C f H B)
    (ζs : M.ζ≤priorPrecision a C f H B) (ts : τ≤priorLinkRate a C)
    (few : g≤2*v) (stock : v*v≤2^paint.rounds)
    (q : Q≤2^(k*(v.log2.log2+1)^j))
    (wideCut : pathDegreeSparseCutoff k j 48 (a/2000)≤v)
    (linkCut : pathDegreeSparseCutoff k j f⁻¹ (priorLinkRate a C/4)≤v)
    (chordCut : priorChordCutoff K a B≤v) :
    X.PathPriorCalibration O M a C f H B δ e τ Q := by
  have E0 := (prior_precision_pos a C f H B a0 C0 f0 H0 B0).1
  obtain ⟨dr,lr⟩ := X.path_prior_dyadic paint.rounds Q k j f (priorLinkRate a C) a f0 E0 a0
    O.order few stock q wideCut linkCut
  obtain ⟨s0,s,m0,tilt,mark,logs,room⟩ := prior_chord_choice K v a B a0 B0 chordCut
  obtain ⟨wide,inflate,ζ1,link,old⟩ := prior_precision_spec a C f H B δ e M.ζ τ
    (((Q:Rat)*f⁻¹)/((2^paint.rounds:Nat):Rat)) a0 a1 C0 f0 H0 B0 δs es ζs ts lr
  have t := Rat.mul_le_mul_of_nonneg_left b (by decide : (0:Rat)≤96)
  have aMark := Rat.le_trans (rat_add_le (Rat.le_refl (a:=(3:Rat))) t) mark
  have l := Rat.mul_le_mul_of_nonneg_right b e0
  have wide' := Rat.mul_le_mul_of_nonneg_left l (by decide : (0:Rat)≤48)
  have link' := Rat.mul_le_mul_of_nonneg_left l
    (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr f0)) (by decide : (0:Rat)≤2))
  exact ⟨E0,s0,s,m0,aMark,tilt,room,logs,inflate,ζ1,by grind only,dr,by grind only,old⟩

end BHPT.AtomPrep.AtomDecomposition.Scaffold
