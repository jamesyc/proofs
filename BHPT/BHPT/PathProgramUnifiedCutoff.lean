module
public import BHPT.PathProgramUnifiedSize

@[expose] public section
namespace BHPT.AtomPrep.Parity.PathUnifiedSetup
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments FrozenHubCopies
open AtomDecomposition Scaffold FamilyAnchorState NativeAnchorRun PathOpening Binary RawThin BulkSnapshot ParityOrientation
variable {c h n : Nat} {U : Orders c (pathSeed c) h} {goal : Rat} (X : PathUnifiedSetup U goal)
local notation "N" => (hostOrder n)

structure Ready (n : Nat) : Prop where
  start : pathOpeningCutoff U X.w X.K X.k (primaryMax c) X.ζ X.u X.π≤n
  rank : X.K+1≤hostOrder n
  fill : pathFillCutoff X.w X.K c≤hostOrder n
  native : pathNativeCutoff X.w X.K c X.k X.L X.a X.u X.τ X.u X.εb≤hostOrder n
  sampler : pathSamplerCutoff X.w X.K c 1 X.k X.a X.δ≤hostOrder n
  hooks : hookCutoff (8*X.k+1) 9 4 X.δ≤hostOrder n
  area : pathAreaCutoff c≤hostOrder n
  screen : pathScreenCutoff X.w X.K X.χ (pathFreshScale c X.a) X.τ≤hostOrder n
  bad : pathBadCutoff X.w X.K X.σ≤hostOrder n
  pins : pathPinTollCutoff X.w X.K c X.a X.u≤hostOrder n
  clip : pathClipCutoff X.w X.K c X.a≤hostOrder n
  paid : bulkPaidCutoff X.K 5 5 (pathGuardCoeff X.w X.K) 20 (pathAmp c) (pathFloor c X.a) X.εb (1/2) ((X.K+1:Nat):Rat) X.τ≤hostOrder n
  matching : path_all_tickets_cutoff X.w X.K c X.a (1/2) X.τ X.base X.prices.apos (by decide +kernel) X.pre.pressure.tiny≤hostOrder n
  parity : parityCut X.z≤hostOrder n
  degree : pathDegreeCutoff X.w X.K c X.a≤hostOrder n
  fence : bulkGuardCutoff (8*(prepCoeff X.w X.K)^2) (2*10) X.L X.τ≤hostOrder n

def cutoff : Nat :=
  max (pathOpeningCutoff U X.w X.K X.k (primaryMax c) X.ζ X.u X.π) (
  max (X.K+1) (
  max (pathFillCutoff X.w X.K c) (
  max (pathNativeCutoff X.w X.K c X.k X.L X.a X.u X.τ X.u X.εb) (
  max (pathSamplerCutoff X.w X.K c 1 X.k X.a X.δ) (
  max (hookCutoff (8*X.k+1) 9 4 X.δ) (
  max (pathAreaCutoff c) (
  max (pathScreenCutoff X.w X.K X.χ (pathFreshScale c X.a) X.τ) (
  max (pathBadCutoff X.w X.K X.σ) (
  max (pathPinTollCutoff X.w X.K c X.a X.u) (
  max (pathClipCutoff X.w X.K c X.a) (
  max (bulkPaidCutoff X.K 5 5 (pathGuardCoeff X.w X.K) 20 (pathAmp c) (pathFloor c X.a) X.εb (1/2) ((X.K+1:Nat):Rat) X.τ) (
  max (path_all_tickets_cutoff X.w X.K c X.a (1/2) X.τ X.base X.prices.apos (by decide +kernel) X.pre.pressure.tiny) (
  max (parityCut X.z) (
  max (pathDegreeCutoff X.w X.K c X.a) (
  max (bulkGuardCutoff (8*(prepCoeff X.w X.K)^2) (2*10) X.L X.τ) (0))))))))))))))))

set_option maxRecDepth 5000 in
theorem ready (big : X.cutoff≤n) : X.Ready n := by
  have t : n≤N := by unfold hostOrder;omega
  unfold cutoff at big
  obtain ⟨h0,big⟩ := Nat.max_le.mp big
  obtain ⟨h1,big⟩ := Nat.max_le.mp big
  obtain ⟨h2,big⟩ := Nat.max_le.mp big
  obtain ⟨h3,big⟩ := Nat.max_le.mp big
  obtain ⟨h4,big⟩ := Nat.max_le.mp big
  obtain ⟨h5,big⟩ := Nat.max_le.mp big
  obtain ⟨h6,big⟩ := Nat.max_le.mp big
  obtain ⟨h7,big⟩ := Nat.max_le.mp big
  obtain ⟨h8,big⟩ := Nat.max_le.mp big
  obtain ⟨h9,big⟩ := Nat.max_le.mp big
  obtain ⟨h10,big⟩ := Nat.max_le.mp big
  obtain ⟨h11,big⟩ := Nat.max_le.mp big
  obtain ⟨h12,big⟩ := Nat.max_le.mp big
  obtain ⟨h13,big⟩ := Nat.max_le.mp big
  obtain ⟨h14,big⟩ := Nat.max_le.mp big
  obtain ⟨h15,big⟩ := Nat.max_le.mp big
  exact ⟨h0,Nat.le_trans h1 t,
    Nat.le_trans h2 t,
    Nat.le_trans h3 t,
    Nat.le_trans h4 t,
    Nat.le_trans h5 t,
    Nat.le_trans h6 t,
    Nat.le_trans h7 t,
    Nat.le_trans h8 t,
    Nat.le_trans h9 t,
    Nat.le_trans h10 t,
    Nat.le_trans h11 t,
    Nat.le_trans h12 t,
    Nat.le_trans h13 t,
    Nat.le_trans h14 t,
    Nat.le_trans h15 t⟩
end BHPT.AtomPrep.Parity.PathUnifiedSetup
