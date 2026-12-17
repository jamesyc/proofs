module
public import BHPT.PathProgramPriorBoard
public import BHPT.PathCaseAPairProjectionBridge
public import BHPT.PathCaseAPairOldTransfer
public import BHPT.PathCaseAPairNoiseMenu
public import BHPT.PathProgramPairProjection

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage Coins Nibble PathCase StageG PinMerge PinColor TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot FamilyAnchorState NativeAnchorRun PinSample
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c) (stock : hostBudget n≤162*c*bareStock F P)
    (cut : pathFillCutoff w K c≤hostOrder n) (fine : pathTiltSeed c≤h)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (prices : PathPrices U n a ζ G) (l0 : 1≤l)
local notation "N" => (hostOrder n)
local notation "r" => A.X.bound.radius
local notation "Seat" => (A.working c0 cut s stock fine)
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)
local notation "Cat" => (A.priorCatalogue s c0 stock cut fine B T prices)
local notation "C₀" => (2+(PColorTargets.anchorFloor G)⁻¹)
local notation "crop" => (A.S.trim A.C A.high A.ok)
variable (M : BulkSelection (A.offer c0 B T))
set_option quotPrecheck false
local notation "Bank" => (M.namedStock (show (A.offer c0 B T).mask=
  A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl))
variable {q : List (List (M.namedStock rfl).Copy)} (paid : Joint (M.namedStock rfl).stock q)
    (pair cap bonus : Nat)
local notation "alloc" => (FrozenHubCopies.allocation (M.namedStock rfl) paid)
local notation "start" => (A.X.chargedAnchors alloc r pair cap)
local notation "pRun" => (2*C₀^4/(N:Rat))
variable (run : NativeAnchorRun A.S.sound (2*(2+(PColorTargets.anchorFloor G)⁻¹)^4/(hostOrder n:Rat))
      (A.X.chargedAnchors ((M.namedStock rfl).allocation paid) A.X.bound.radius pair cap)
      (A.X.chargedAnchors ((M.namedStock rfl).allocation paid) A.X.bound.radius pair cap).cur.todo)
    {Y : NativeAnchorState A.S.D (hostOrder n)
      (A.X.oldSlots ((M.namedStock rfl).allocation paid))
      (A.X.oldEdges ((M.namedStock rfl).allocation paid))}
    {tr : Trace (hostOrder n)} (hit : run.Reaches Y tr)
    (live : Y.ShortReady A.X.hub A.X.bound.radius pair cap bonus)
    {δ e εb μ : Rat}
local notation "st" => (BulkGauge.state Paint M.d M.k M.ω)
variable (win : BulkWindow (A.priorCatalogue s c0 stock cut fine B T prices)
  (M.namedStock rfl).actualState M.σ δ e εb μ)
local notation "H" => (A.priorBoard s c0 stock cut fine B T prices l0 M paid pair cap bonus run hit live win)

local notation "preGround" => (A.X.scaffoldPalette.ground A.X.hub A.X.bound.radius)
local notation "AP" => (A.priorPaint B T)
local notation "ink" => SColorScale.ink


local notation "hcap" => (prior_floor_small c0 prices)
local notation "snap" => (A.priorSnapshot B T c0)

theorem prior_board_before_eq : (H).before=Seat := by
  have eq := A.prior_board_seed s c0 stock cut fine B T prices l0 M paid pair cap bonus run hit live win
  exact congrArg (fun q : BulkSeed A.R N 5=>(⟨q.p,q.law,q.trials⟩ : SeatPlan A.R N)) eq

theorem prior_board_read_seat_eq : (H).readSeat=Seat := by
  have q := A.prior_board_before_eq s c0 stock cut fine B T prices l0 M paid pair cap bonus run hit live win
  exact (H).read_seat_eq Seat rfl (fun a=>congrFun (congrArg (fun t : SeatPlan A.R N=>t.law) q) a)


set_option maxHeartbeats 4000000 in
/-- Combine the enrolled color projection and both payments on the actual
old sample and actual continued anchor trace. The signed meter never
selects a separate favorable draw. -/
theorem prior_board_arrival_mean (logMin : 16≤(hostOrder n).log2) (e0 : 0≤e) (ζ0 : 0≤M.ζ) {u : Rat} (u0 : 0≤u)
    (read : ∀ z∈A.priorPhysicalPairColumns s c0 stock cut fine B T prices l0 logMin,z.Read Paint M.d M.k M.ω M.σ δ e)
    (link : ∀ z,∀ h : A.X.HostHub,(AP).staticSlot h.val.guest z=true→
      (snap).tested hcap z M h δ e ∧ (snap).fee hcap z M h (primaryMax c) δ e≤u)
    {εfresh εold η τ : Rat}
    (fresh : ∀ f,(N:Rat)*(H).pathArrivalMean run f tr≤(H).pathPaidArrivalBank AP start f+εfresh)
    (old : ∀ f,(H).pathPaidArrivalBank AP start f≤(H).pathPaidProjection AP A.X Bank f+εold)
    (total : ∀ f : Edge N,A.priorPairDetCharge s c0 stock cut fine B T l0 M (δ:=δ) (e:=e) (u:=u) f+
      εfresh+εold+(N:Rat)*τ≤(N:Rat)^2*η) :
    ∀ f : Edge N,f.low∉(H).ground.banned (.inl f.high) →
      (N:Rat)*(H).pathArrivalMean run f tr-(H).before.pairTarget f≤(N:Rat)^2*η-(N:Rat)*τ := by
  intro f on
  let J := H
  have ids := A.prior_board_ids s c0 stock cut fine B T prices l0 M paid pair cap bonus run hit live win
  have seat := A.prior_board_before_eq s c0 stock cut fine B T prices l0 M paid pair cap bonus run hit live win
  have det := A.prior_pair_paid_projection s c0 stock cut fine B T prices l0 logMin M e0 ζ0 u0 f on read link
  exact J.path_native_arrival_mean AP A.X Bank Seat seat preGround Paint ink st M.σ
    rfl rfl rfl rfl rfl ids.1.symm ids.2.1.symm run f (fresh f) (old f) (total f) det

end BHPT.AtomPrep.Parity.PathOpening
