module
public import BHPT.PathProgramNativeReportRows
public import BHPT.PathCaseANativeBankLive

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot
open FamilyAnchorState NativeAnchorRun
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c) (stock : hostBudget n≤162*c*bareStock F P)
    (cut : pathFillCutoff w K c≤hostOrder n) (fine : pathTiltSeed c≤h)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
local notation "N" => hostOrder n
local notation "seat" => A.working c0 cut s stock fine
local notation "PinP" => A.priorPaint B T
local notation "C₀" => (2+(PColorTargets.anchorFloor G)⁻¹)
local notation "Crop" => (A.S.trim A.C A.high A.ok)
local notation "D₀" => (2*hubQuota w K N)

variable (H : BulkBoard A.R (hostOrder n) 5) (early : H.Earlier)
    (roster : H.bank.roster=A.X.hub) (reach : H.reach=A.X.bound.radius)
    (laws : ∀ a,(H.cell a).source=(A.working c0 cut s stock fine).law a)
    (w0 : 0<w) (l0 : 0<l)
    (pair cap bonus : Nat) (pair0 : 0<pair) (cap0 : 0<cap)
    {O : Fin g→List (Fin (hostOrder n))} {E : List (Edge (hostOrder n))}
    {X₀ X₁ : NativeAnchorState A.S.D (hostOrder n) O E} {W : List (Fin g)} {tr : Trace (hostOrder n)}
    (R : NativeAnchorRun A.S.sound (2*(2+(PColorTargets.anchorFloor G)⁻¹)^4/(hostOrder n:Rat)) X₀ W)
    (balance : X₀.cur.todoBalance W) (hit : R.Reaches X₁ tr) (names : H.label=X₁.cur.label)
    (posted : R.Consistent (fun Q=>Q.ShortReady A.X.hub A.X.bound.radius pair cap bonus)
      (fun Q i h row=>row.tags=(aux (A.priorPaint B T)).tags H.status H.tape ∧
        row.charge=anchorCharge A.S.D i ((A.S.D i).current (Q.cur.A i).1 h)))
    {err : Rat} (err0 : 0≤err)
    {limit : Fin g→Nat} {exp : Nat} {price : Rat}
    (ready : A.S.D.Ready limit w (hostOrder n) exp price (2+(PColorTargets.anchorFloor G)⁻¹))

local notation "Width" => Program.pathRailWidth N w K l H.reach D₀ pair cap bonus

set_option maxHeartbeats 800000 in
include w0 l0 pair0 cap0 laws early posted hit names reach roster balance ready err0 in
theorem prior_native_report_fresh (quotes : ∀ i,H.AllRows (PinP) (prepRadius A.Z) Width i
      (2*C₀^4/(N:Rat)) err)
    (i : Fin g) (Q : BulkReport H i) (live : Q.factor≠0) :
    Box ((Q.pulse.onOriginal A.S.D).compensator R tr/(N:Rat)) (6*err) := by
  have radius : 2*prepRadius A.Z≤H.reach := by rw [reach,A.frame.radius];omega
  have rails := A.S.path_native_report_rails H A.X w0 l0 s.upper roster (prepRadius A.Z)
    pair cap bonus D₀ radius pair0 cap0 A.incidence i
  have post : H.OriginalPosted (PinP) pair cap bonus R := by
    unfold BulkBoard.OriginalPosted
    rw [roster,reach]
    exact posted
  exact Q.drift_on_original (U:=A.S.D) (fun _=>rfl) early live
    (A.prior_native_report_base s c0 stock cut fine B T H laws i)
    (A.S.costed A.C A.high A.ok l0) (Crop).recrop err0 rails (quotes i) names R balance post hit ready

end BHPT.AtomPrep.Parity.PathOpening
