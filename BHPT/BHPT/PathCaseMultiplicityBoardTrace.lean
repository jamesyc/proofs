module
public import BHPT.PathCaseMultiplicityTraceChoice
public import BHPT.PathCaseMultiplicityWatchTrace
public import BHPT.PathCaseMultiplicityBuilt
public import BHPT.PathCaseMultiplicityExterior

@[expose] public section

/-! Original board installation of the already paid chronological
outcome. Its exact physical exterior and unchanged Stage A watch
receipt survive the eventual same-outcome selection. -/
namespace BHPT.AtomPrep.Parity.Program
open Coins Nibble Binary PathCase StageG CPanel Decomp PinMerge

variable {g K w l b c : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l (hostOrder b)) {J₀ : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans J₀) (high : 2≤baseCut w K (hostOrder b)) (ok : ∀ i,(S.plans i).Allowed (C i))
    (I : S.D.Installed (hostOrder b))
    {R : (S.trim C high ok).body.Expansion} (B : BulkBoard R (hostOrder b) c)
    (M : B.Changes)
variable {power cap : Nat} {L ν η κ Q ε : Rat}
variable (P : RoundingSchedule (2*K+2) 1 κ Q Q η)
variable (tests : List (BulkWatch B.job)) {keep : NativePort (hostOrder b) g→Bool}

local notation "Main" => (B.policyAt M false)
local notation "Tmain" => (BulkProgram.live B.status B.tape Main)
local notation "Ures" => (BulkProgram.live B.status B.tape (B.policyAt M true))
local notation "Gord" => (atomChoiceHypergraph Tmain)
local notation "Gpad" => (padRank Gord (2*K+2))
local notation "OrigWeight" => (BulkProgram.normalized B.status B.tape Main)
local notation "Ids" => (bulkRows tests)
local notation "Tau" => (bulkTest Tmain OrigWeight)
local notation "Sites" => (bulkSites B.job)
local notation "TauP" => (fun (f : BulkIndex B.job)=>liftTest (2*K+2) (Tau f))
local notation "SitesP" => (fun (f : BulkIndex B.job)=>List.map (oldSite (List.length Tmain) (2*K+2)) (Sites f))

theorem build_from_trajectory_with_view
    (A : CalibratedHistorySpec Gpad P.J (2*K+2) (hostOrder b) power (fractionRows Gpad OrigWeight Ids TauP) Ids TauP SitesP
      P.surv P.lam P.rowNoise (P.supportNoise*(hostOrder b:Rat)) (2*(P.mixedNoise*(hostOrder b:Rat))) P.rowNoise
      (Q*energyConstant (2*K+2) κ*P.lam*P.lam*(hostOrder b:Rat)))
    (own : B.paint.PrivateInk B.ink) (bits : ∀ a,(B.status a).protectedBit= !(keep a))
    (view : B.Built M keep tests ε→Exterior C b)
    (read : ∀ (Q : B.Built M keep tests ε) (a : Tip C),(view Q).image (site C a).1 (site C a).2 =
      (Q.paid.pick (S.locator C high ok a).1).atFree (S.actualSortedTip C high ok R a))
    (data : FractionalTests Gord OrigWeight (2*K+2) 1 κ (BulkIndex B.job) Ids Tau Sites)
    (κ1 : 1≤κ) (size : ∀ i∈Ids,((Sites i).length:Rat)≤Q*(hostOrder b:Rat))
    (meter : ∀ W∈tests,BulkMeter B.job κ W)
    (total : η*(hostOrder b:Rat)+(((K+3)*cap:Nat):Rat)*κ≤ε*(hostOrder b:Rat))
    (reserve : BulkReserve Tmain Ures K L ν)
    (L0 : 0≤L) (ν0 : 0<ν) (v0 : 0<hostOrder b) (rank : ∀ a,(B.job a).free≤K)
    (cap0 : 0<cap) (linear : η*(hostOrder b:Rat)≤(cap:Rat))
    (square : (g:Rat)*(η*(hostOrder b:Rat))≤((2*cap*cap:Nat):Rat))
    (one : (cap:Rat)*bulkOnePrice (hostOrder b) K L ν ≤ 1/(100*((K:Rat)+1)))
    (two : (cap:Rat)*(cap:Rat)*bulkTwoPrice (hostOrder b) K L ν ≤ 1/(100*((K:Rat)+1))) :
    let factory := reserve.native_factory (B:=2*K+2) L0 ν0 v0 η rank cap0 linear square one two
    ∀ (z : List (History Gpad)×Rat)
      (_h : z∈histories (A.steps.map BoundedStep.trial) (initial Gpad,[]))
      (w : List (BackupSnapshot Ures (factory.unpaid z.1) cap)×Rat)
      (_hw : w∈histories (((factory.plan z.1).steps (fun _=>none)).map BoundedStep.trial) (factory.start z.1)),
    factory.success A ⟨z.1,w.1⟩=true →
    Nonempty (CertifiedPlacement Main B.status B.tape
      (fun t : Tip C=>(S.locator C high ok t).1) (S.actualSortedTip C high ok R)
      factory ⟨z.1,w.1⟩
      (fun E paid=>∃ W : B.Built M keep tests ε,W.paid=paid ∧ E=view W)) := by
  intro factory z hz u hu pass
  have okz := (Bool.and_eq_true_iff.mp pass).1
  obtain ⟨y,U,rec,ending,backup,eq,watch⟩ := actual_watch_trace P tests reserve A data κ1 size meter total
    L0 ν0 v0 rank cap0 linear square one two z hz okz u hu
  let Q := B.built_from_receipt M rec own bits watch
  let E := view Q
  exact ⟨⟨y,U,projectPad Gord (2*K+2) y.1,rec,E,ending,backup,rfl,eq,
    read Q,⟨Q,rfl,rfl⟩⟩⟩

theorem build_from_one_trajectory
    (A : CalibratedHistorySpec Gpad P.J (2*K+2) (hostOrder b) power (fractionRows Gpad OrigWeight Ids TauP) Ids TauP SitesP
      P.surv P.lam P.rowNoise (P.supportNoise*(hostOrder b:Rat)) (2*(P.mixedNoise*(hostOrder b:Rat))) P.rowNoise
      (Q*energyConstant (2*K+2) κ*P.lam*P.lam*(hostOrder b:Rat)))
    (align : B.job=R.table I.label I.slotOK I.edgeOK)
    (own : B.paint.PrivateInk B.ink) (bits : ∀ a,(B.status a).protectedBit= !(keep a))
    (data : FractionalTests Gord OrigWeight (2*K+2) 1 κ (BulkIndex B.job) Ids Tau Sites)
    (κ1 : 1≤κ) (size : ∀ i∈Ids,((Sites i).length:Rat)≤Q*(hostOrder b:Rat))
    (meter : ∀ W∈tests,BulkMeter B.job κ W)
    (total : η*(hostOrder b:Rat)+(((K+3)*cap:Nat):Rat)*κ≤ε*(hostOrder b:Rat))
    (reserve : BulkReserve Tmain Ures K L ν)
    (L0 : 0≤L) (ν0 : 0<ν) (v0 : 0<hostOrder b) (rank : ∀ a,(B.job a).free≤K)
    (cap0 : 0<cap) (linear : η*(hostOrder b:Rat)≤(cap:Rat))
    (square : (g:Rat)*(η*(hostOrder b:Rat))≤((2*cap*cap:Nat):Rat))
    (one : (cap:Rat)*bulkOnePrice (hostOrder b) K L ν ≤ 1/(100*((K:Rat)+1)))
    (two : (cap:Rat)*(cap:Rat)*bulkTwoPrice (hostOrder b) K L ν ≤ 1/(100*((K:Rat)+1))) :
    let factory := reserve.native_factory (B:=2*K+2) L0 ν0 v0 η rank cap0 linear square one two
    ∀ (z : List (History Gpad)×Rat)
      (_h : z∈histories (A.steps.map BoundedStep.trial) (initial Gpad,[]))
      (w : List (BackupSnapshot Ures (factory.unpaid z.1) cap)×Rat)
      (_hw : w∈histories (((factory.plan z.1).steps (fun _=>none)).map BoundedStep.trial) (factory.start z.1)),
    factory.success A ⟨z.1,w.1⟩=true →
    Nonempty (CertifiedPlacement Main B.status B.tape
      (fun t : Tip C=>(S.locator C high ok t).1) (S.actualSortedTip C high ok R)
      factory ⟨z.1,w.1⟩
      (fun E paid=>∃ W : B.Built M keep tests ε,W.paid=paid ∧ E=S.exterior_from_paid C high ok I B align W.paid)) := by
  exact S.build_from_trajectory_with_view C high ok B M P tests A own bits
    (fun Q=>S.exterior_from_paid C high ok I B align Q.paid)
    (fun Q=>S.exterior_from_paid_endpoint C high ok I B align Q.paid)
    data κ1 size meter total reserve L0 ν0 v0 rank cap0 linear square one two

end BHPT.AtomPrep.Parity.Program
