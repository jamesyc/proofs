module
public import BHPT.PathCaseAPairLiveReports
public import BHPT.PathCaseANativeBankLive
public import BHPT.PathCaseAPaintP3

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary Decomp AtomDecomposition
open FamilyAnchorState FamilyAnchorState.NativeAnchorRun
variable {v g c K w : Nat} {i : Fin g} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c) (M : B.Changes)

/-- The four observed calls in the common signed original report
bank. A marked child is charged at its actual parent, not its old
ordinary transition; the unmarked interior gets the actual two-slot measure. -/
inductive PathReportKind (v : Nat) where
  | occupation : Fin v→PathReportKind v
  | parent : Fin v→PathReportKind v
  | degree : Fin v→PathReportKind v
  | interior : Fin v→Fin v→PathReportKind v

noncomputable def pathReport (i : Fin g) : PathReportKind v→BulkReport B i
  | .occupation y=>B.census i y (B.ordinaryCoefficient M) (B.ordinary_coefficient_good M)
  | .parent y=>B.census i y (B.spurParents M) (B.spur_parents_coeffs M)
  | .degree y=>B.census i y (B.plainPathDegree M) (B.plain_path_coeffs M)
  | .interior y z=>B.ordinaryInner M i y z

theorem path_report_peak (i : Fin g) (kind : PathReportKind v) {C : Rat}
    (slot : B.floor⁻¹*B.amp≤C) (edge : B.floor⁻¹*B.amp^2≤C) :
    (B.pathReport M i kind).peak≤C := by
  have one : B.floor⁻¹*B.amp^1≤C := by rwa [Rat.pow_one]
  cases kind
  · exact one
  · exact one
  · exact one
  · exact edge

variable {limit L : Fin g→Nat} {exp : Nat} {price C err t n : Rat}
    {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : U.Sound}
    {A Z : NativeAnchorState U v O E} {W : List (Fin g)} {tr : Trace v}

theorem path_reports_same_original
    (trim : U.Trim) (body : D=trim.body) (dom : D.Recrop U) (early : B.Earlier) (zero : ∀ i,(A.cur.A i).1=0)
    (names : B.label=Z.cur.label) (N : NativeAnchorRun good p A W)
    (ready : U.Ready L w v exp price C) (cost : D.Costed w v limit)
    (X : U.Scaffold v) {Y : List (Fin v)} {r : Nat}
    (J : ActualHubAllocation X.hub (X.actualPinPool Y r)) (keep : X.extendsOld J B.label)
    (peakSlot : B.floor⁻¹*B.amp≤C) (peakEdge : B.floor⁻¹*B.amp^2≤C)
    (pin : ∀ i kind,let Q := B.pathReport M i kind
      Q.factor≠0 → Box (X.paidScore J (Q.scaledRow v)) t)
    (res : ∀ i kind,BulkSeed.NewScore ((B.pathReport M i kind).pulse.onOriginal U) N Z tr U err C)
    (drift : ∀ i kind,let Q := B.pathReport M i kind
      Q.factor≠0 → Box ((Q.pulse.onOriginal U).compensator N tr/(v:Rat)) n)
    (fee0 : 0≤t+(err+n)) :
    ∀ i kind,(B.pathReport M i kind).Banked (t+(err+n)) := by
  subst D
  intro i kind
  exact (B.pathReport M i kind).path_bank_live trim dom early (zero i) names N ready cost X J
    (B.path_report_peak M i kind peakSlot peakEdge) keep (pin i kind) (res i kind) (drift i kind) fee0

end BHPT.AtomPrep.PinMerge.BulkBoard
