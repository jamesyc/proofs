module
public import BHPT.PathCaseATicketBudget
public import BHPT.PathCaseMultiplicityBoardTrace
public import BHPT.PathCaseMultiplicityMarkedChart

@[expose] public section

namespace BHPT.AtomPrep.Parity.Program
open Coins Nibble Binary PathCase StageG CPanel Decomp PinMerge

variable {g K w l b c : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l (hostOrder b)) {J₀ : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans J₀) (high : 2≤baseCut w K (hostOrder b)) (ok : ∀ i,(S.plans i).Allowed (C i))
    (I : S.D.Installed (hostOrder b))
    {R : (S.trim C high ok).body.Expansion} (B : BulkBoard R (hostOrder b) c)
    (clean : R.clean (S.flagged C high ok))
variable {power cap : Nat} {L ν η κ Q ε : Rat}
variable (P : RoundingSchedule (2*K+2) 1 κ Q Q η)
variable (tests : List (BulkWatch B.job)) {keep : NativePort (hostOrder b) g→Bool}

local notation "M" => (S.pathChanges C high ok clean B)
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

include I in
/-- One exact prepared P3 board produces the Stage A signed/degree
watch receipt and the Stage B scatter cap simultaneously. -/
theorem pay_and_scatter_all_tickets
    (A : CalibratedHistorySpec Gpad P.J (2*K+2) (hostOrder b) power (fractionRows Gpad OrigWeight Ids TauP) Ids TauP SitesP
      P.surv P.lam P.rowNoise (P.supportNoise*(hostOrder b:Rat)) (2*(P.mixedNoise*(hostOrder b:Rat))) P.rowNoise
      (Q*energyConstant (2*K+2) κ*P.lam*P.lam*(hostOrder b:Rat)))
    (same : A.weight=OrigWeight) (nn : ∀ e,0≤A.weight e)
    (own : B.paint.PrivateInk B.ink) (bits : ∀ a,(B.status a).protectedBit= !(keep a))
    (view : B.Built M keep tests ε→Exterior C b)
    (read : ∀ (Q : B.Built M keep tests ε) (a : Tip C),(view Q).image (site C a).1 (site C a).2 =
      (Q.paid.pick (S.locator C high ok a).1).atFree (S.actualSortedTip C high ok R a))
    (live : B.Current M) (loose : ∀ a,(B.cell a).Loose (M a))
    (data : FractionalTests Gord OrigWeight (2*K+2) 1 κ (BulkIndex B.job) Ids Tau Sites)
    (κ1 : 1≤κ) (size : ∀ i∈Ids,((Sites i).length:Rat)≤Q*(hostOrder b:Rat))
    (meter : ∀ W∈tests,BulkMeter B.job κ W)
    (total : η*(hostOrder b:Rat)+(((K+3)*cap:Nat):Rat)*κ≤ε*(hostOrder b:Rat))
    (reserve : BulkReserve Tmain Ures K L ν)
    (L0 : 0≤L) (ν0 : 0<ν) (v0 : 0<hostOrder b) (rank : ∀ a,(B.job a).free≤K)
    (available : g≤hostOrder b ∨ (tickets C).length≤(hostOrder b)^2) (cap0 : 0<cap) (linear : η*(hostOrder b:Rat)≤(cap:Rat))
    (square : (g:Rat)*(η*(hostOrder b:Rat))≤((2*cap*cap:Nat):Rat))
    (one : (cap:Rat)*bulkOnePrice (hostOrder b) K L ν ≤ 1/(100*((K:Rat)+1)))
    (two : (cap:Rat)*(cap:Rat)*bulkTwoPrice (hostOrder b) K L ν ≤ 1/(100*((K:Rat)+1)))
    (role : Rat) (role0 : 0≤role)
    (price : B.floor⁻¹+roleError K B.amp B.floor B.δ B.error B.ε B.μ≤role)
    (room : 2*P.J≤hostOrder b)
    (large : stageBTailCut P.J (queryNumerator K (proposalAmplifier P) role L ν)≤hostOrder b) :
    ∃ Q₀ : B.Built M keep tests ε, ∀ x y,x≠y→
      (tickets C).countP (actualPairHit (view Q₀) x y)
        ≤ fourthUp (hostOrder b)+11 := by
  let d := proposalAmplifier P
  let num := queryNumerator K d role L ν
  have d0 : 0≤d := proposalAmplifier_nonneg P
  have num0 : 0≤num := Rat.add_nonneg (Rat.mul_nonneg d0 role0)
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) Rat.natCast_nonneg)
      (Rat.mul_nonneg L0 (Rat.le_of_lt (Rat.inv_pos.mpr ν0))))
  have ⟨_,p0,half,allow⟩ := queryNumerator_pays (hostOrder b) K d role L ν d0 role0 L0 ν0 v0
  let Rsv := reserve.native_factory (B:=2*K+2) L0 ν0 v0 η rank cap0 linear square one two
  let owner := fun (t : Tip C)=>(S.locator C high ok t).1
  let pos := S.actualSortedTip C high ok R
  let post := fun E paid=>∃ W : B.Built M keep tests ε,W.paid=paid ∧ E=view W
  have mk Z Y hz hy good := S.build_from_trajectory_with_view C high ok B M P tests A own bits view read data
    κ1 size meter total reserve L0 ν0 v0 rank cap0 linear square one two Z hz Y hy good
  obtain ⟨z,hz,yes,cert,scatter⟩ := select_certificate_all_tickets Main B.status B.tape owner pos A Rsv num num0 p0 half
    room large available v0 post mk
    (fun X len nd distinct => S.every_chart_atom_distinct C high ok I X len nd distinct)
    (fun x y X len nd distinct orient _ ol=>S.original_chart_book C high ok I clean B v0 live loose A same nn
      (Rat.le_of_lt P.lam0) d _ d0 (proposalAmplifier_bound P) (allow _ price) X len nd distinct x y orient ol)
  obtain ⟨W,_,src⟩ := cert.checked
  exact ⟨W,src ▸ scatter⟩

include I in

theorem pay_and_scatter_with_count
    (A : CalibratedHistorySpec Gpad P.J (2*K+2) (hostOrder b) power (fractionRows Gpad OrigWeight Ids TauP) Ids TauP SitesP
      P.surv P.lam P.rowNoise (P.supportNoise*(hostOrder b:Rat)) (2*(P.mixedNoise*(hostOrder b:Rat))) P.rowNoise
      (Q*energyConstant (2*K+2) κ*P.lam*P.lam*(hostOrder b:Rat)))
    (same : A.weight=OrigWeight) (nn : ∀ e,0≤A.weight e)
    (own : B.paint.PrivateInk B.ink) (bits : ∀ a,(B.status a).protectedBit= !(keep a))
    (view : B.Built M keep tests ε→Exterior C b)
    (read : ∀ (Q : B.Built M keep tests ε) (a : Tip C),(view Q).image (site C a).1 (site C a).2 =
      (Q.paid.pick (S.locator C high ok a).1).atFree (S.actualSortedTip C high ok R a))
    (live : B.Current M) (loose : ∀ a,(B.cell a).Loose (M a))
    (data : FractionalTests Gord OrigWeight (2*K+2) 1 κ (BulkIndex B.job) Ids Tau Sites)
    (κ1 : 1≤κ) (size : ∀ i∈Ids,((Sites i).length:Rat)≤Q*(hostOrder b:Rat))
    (meter : ∀ W∈tests,BulkMeter B.job κ W)
    (total : η*(hostOrder b:Rat)+(((K+3)*cap:Nat):Rat)*κ≤ε*(hostOrder b:Rat))
    (reserve : BulkReserve Tmain Ures K L ν)
    (L0 : 0≤L) (ν0 : 0<ν) (v0 : 0<hostOrder b) (rank : ∀ a,(B.job a).free≤K)
    (available : g≤hostOrder b ∨ (tickets C).length≤(hostOrder b)^2) (cap0 : 0<cap) (linear : η*(hostOrder b:Rat)≤(cap:Rat))
    (square : (g:Rat)*(η*(hostOrder b:Rat))≤((2*cap*cap:Nat):Rat))
    (one : (cap:Rat)*bulkOnePrice (hostOrder b) K L ν ≤ 1/(100*((K:Rat)+1)))
    (two : (cap:Rat)*(cap:Rat)*bulkTwoPrice (hostOrder b) K L ν ≤ 1/(100*((K:Rat)+1)))
    (role : Rat) (role0 : 0≤role)
    (price : B.floor⁻¹+roleError K B.amp B.floor B.δ B.error B.ε B.μ≤role)
    (room : 2*P.J≤hostOrder b)
    (large : stageBTailCut P.J (queryNumerator K (proposalAmplifier P) role L ν)≤hostOrder b) :
    ∃ Q₀ : B.Built M keep tests ε, ∀ x y,x≠y→
      (allSevenPairs (view Q₀)).countP (pairTest x y)
        ≤ fourthUp (hostOrder b)+11 := by
  obtain ⟨R,cap⟩ := S.pay_and_scatter_all_tickets C high ok I B clean P tests A same nn
    own bits view read live loose data κ1 size meter total reserve L0 ν0 v0 rank available cap0
    linear square one two role role0 price room large
  exact ⟨R,crop_hit_to_seven (view R) _ cap⟩

include I in
theorem pay_and_scatter_with_view
    (A : CalibratedHistorySpec Gpad P.J (2*K+2) (hostOrder b) power (fractionRows Gpad OrigWeight Ids TauP) Ids TauP SitesP
      P.surv P.lam P.rowNoise (P.supportNoise*(hostOrder b:Rat)) (2*(P.mixedNoise*(hostOrder b:Rat))) P.rowNoise
      (Q*energyConstant (2*K+2) κ*P.lam*P.lam*(hostOrder b:Rat)))
    (same : A.weight=OrigWeight) (nn : ∀ e,0≤A.weight e)
    (own : B.paint.PrivateInk B.ink) (bits : ∀ a,(B.status a).protectedBit= !(keep a))
    (view : B.Built M keep tests ε→Exterior C b)
    (read : ∀ (Q : B.Built M keep tests ε) (a : Tip C),(view Q).image (site C a).1 (site C a).2 =
      (Q.paid.pick (S.locator C high ok a).1).atFree (S.actualSortedTip C high ok R a))
    (live : B.Current M) (loose : ∀ a,(B.cell a).Loose (M a))
    (data : FractionalTests Gord OrigWeight (2*K+2) 1 κ (BulkIndex B.job) Ids Tau Sites)
    (κ1 : 1≤κ) (size : ∀ i∈Ids,((Sites i).length:Rat)≤Q*(hostOrder b:Rat))
    (meter : ∀ W∈tests,BulkMeter B.job κ W)
    (total : η*(hostOrder b:Rat)+(((K+3)*cap:Nat):Rat)*κ≤ε*(hostOrder b:Rat))
    (reserve : BulkReserve Tmain Ures K L ν)
    (L0 : 0≤L) (ν0 : 0<ν) (v0 : 0<hostOrder b) (rank : ∀ a,(B.job a).free≤K)
    (rows : g≤hostOrder b) (cap0 : 0<cap) (linear : η*(hostOrder b:Rat)≤(cap:Rat))
    (square : (g:Rat)*(η*(hostOrder b:Rat))≤((2*cap*cap:Nat):Rat))
    (one : (cap:Rat)*bulkOnePrice (hostOrder b) K L ν ≤ 1/(100*((K:Rat)+1)))
    (two : (cap:Rat)*(cap:Rat)*bulkTwoPrice (hostOrder b) K L ν ≤ 1/(100*((K:Rat)+1)))
    (role : Rat) (role0 : 0≤role)
    (price : B.floor⁻¹+roleError K B.amp B.floor B.δ B.error B.ε B.μ≤role)
    (room : 2*P.J≤hostOrder b)
    (large : stageBTailCut P.J (queryNumerator K (proposalAmplifier P) role L ν)≤hostOrder b) :
    ∃ Q₀ : B.Built M keep tests ε, ∀ x y,x≠y→
      (allSevenPairs (view Q₀)).countP (pairTest x y)
        ≤ fourthUp (hostOrder b)+11 := by
  exact S.pay_and_scatter_with_count C high ok I B clean P tests A same nn own bits view read live loose data
    κ1 size meter total reserve L0 ν0 v0 rank (.inl rows) cap0 linear square one two role role0 price room large

theorem pay_and_scatter_on_board
    (A : CalibratedHistorySpec Gpad P.J (2*K+2) (hostOrder b) power (fractionRows Gpad OrigWeight Ids TauP) Ids TauP SitesP
      P.surv P.lam P.rowNoise (P.supportNoise*(hostOrder b:Rat)) (2*(P.mixedNoise*(hostOrder b:Rat))) P.rowNoise
      (Q*energyConstant (2*K+2) κ*P.lam*P.lam*(hostOrder b:Rat)))
    (same : A.weight=OrigWeight) (nn : ∀ e,0≤A.weight e)
    (align : B.job=R.table I.label I.slotOK I.edgeOK)
    (own : B.paint.PrivateInk B.ink) (bits : ∀ a,(B.status a).protectedBit= !(keep a))
    (live : B.Current M) (loose : ∀ a,(B.cell a).Loose (M a))
    (data : FractionalTests Gord OrigWeight (2*K+2) 1 κ (BulkIndex B.job) Ids Tau Sites)
    (κ1 : 1≤κ) (size : ∀ i∈Ids,((Sites i).length:Rat)≤Q*(hostOrder b:Rat))
    (meter : ∀ W∈tests,BulkMeter B.job κ W)
    (total : η*(hostOrder b:Rat)+(((K+3)*cap:Nat):Rat)*κ≤ε*(hostOrder b:Rat))
    (reserve : BulkReserve Tmain Ures K L ν)
    (L0 : 0≤L) (ν0 : 0<ν) (v0 : 0<hostOrder b) (rank : ∀ a,(B.job a).free≤K)
    (rows : g≤hostOrder b) (cap0 : 0<cap) (linear : η*(hostOrder b:Rat)≤(cap:Rat))
    (square : (g:Rat)*(η*(hostOrder b:Rat))≤((2*cap*cap:Nat):Rat))
    (one : (cap:Rat)*bulkOnePrice (hostOrder b) K L ν ≤ 1/(100*((K:Rat)+1)))
    (two : (cap:Rat)*(cap:Rat)*bulkTwoPrice (hostOrder b) K L ν ≤ 1/(100*((K:Rat)+1)))
    (role : Rat) (role0 : 0≤role)
    (price : B.floor⁻¹+roleError K B.amp B.floor B.δ B.error B.ε B.μ≤role)
    (room : 2*P.J≤hostOrder b)
    (large : stageBTailCut P.J (queryNumerator K (proposalAmplifier P) role L ν)≤hostOrder b) :
    ∃ Q₀ : B.Built M keep tests ε, ∀ x y,x≠y→
      (allSevenPairs (S.exterior_from_paid C high ok I B align Q₀.paid)).countP (pairTest x y)
        ≤ fourthUp (hostOrder b)+11 := by
  exact S.pay_and_scatter_with_view C high ok I B clean P tests A same nn own bits
    (fun Q=>S.exterior_from_paid C high ok I B align Q.paid)
    (fun Q=>S.exterior_from_paid_endpoint C high ok I B align Q.paid)
    live loose data κ1 size meter total reserve L0 ν0 v0 rank rows cap0 linear square one two role role0 price room large

end BHPT.AtomPrep.Parity.Program
