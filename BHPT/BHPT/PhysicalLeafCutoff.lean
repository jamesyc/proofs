module
public import BHPT.PhysicalLeafPrecision

@[expose] public section
namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion TerminalMoments SmallMenu PinSample
variable {g n c v : Nat} {F : Family g}

variable (c0 : 0<c)
local notation "A" => primaryFloor c
local notation "M" => primaryMax c
local notation "κ" => prepKappa c
local notation "χ" => prepChi c
local notation "α" => prepAmp c
local notation "γ" => prepGamma c c0

local notation "ε" => prepEps c0
local notation "ρ" => prepFloor c ε
local notation "σ" => prepSigma c ε
local notation "chart" => TipBook.Tape.chartRate ρ

open Scaffold.Price
local notation "m" => prepMeter c0
local notation "τ" => prepTau c0
local notation "tick" => structureTick chart α ρ M ε m
local notation "base" => pressureTick chart α ρ M ε m
local notation "A₀" => (8+loadMultiple m+loadMultiple m)
local notation "μ" => ((1:Rat)/2)
local notation "peak" => (M+1+M/(4*((1-χ)*(1-χ))))
local notation "weight" => (ρ⁻¹*α)


local notation "bill" => prepBill c0
local notation "ζ" => prepZeta c0
local notation "L" => prepLoad c0
local notation "W" => prepWidth c0
local notation "K" => prepAtoms c0
local notation "π" => prepDraw c0 K
local notation "H" => prepCoeff W K
local notation "Q" => 2*hubQuota W K v
local notation "D" => prepMask W K v
local notation "pair" => topCut W K v
local notation "coeff" => 3*scaleIndex K m (prepMarks c) H α ρ chart M
local notation "maxRate" => max weight (ρ⁻¹*α^2)

/-- A single maximum of finite, host-independent integers.
The matching amplification exponent is 10, not the variable
geometric radius of the menu. -/
def prepHostCutoff : Nat :=
  [tapeCutoff W K c π,
   20,
   K+1,
   2^(max 16 (max L W)),
   L,
   2*m,
   pairedScaleCutoff K m H 10 8 M ζ τ base weight,
   primaryReserveCutoff K m H 10 L chart γ τ,
   bulkGuardCutoff (8*H^2) 20 L tick,
   PinToll.tollCutoff (8*H^2) 20 α ρ M bill,
   nativeSignedCutoff 4 base (pairCharge (5*K) m weight),
   nativeSignedCutoff 4 base (BulkPulse.levy 24 48 (2*(weight*chart^3))),
   priceLimit 4 24 48 base (2*(weight*chart^3)),
   jointPriceLimit 8 W K bill maxRate,
   bulkAlarmCutoff K 8 bill maxRate,
   bulkCylinderSampleCutoff (jointPower K+1) coeff 10 π,
   terminalProtectionCutoff (jointPower K+1) π,
   pinReadCutoff H 10 τ,
   bulkPaidCutoff K 5 4 H 10 α ρ π μ ((K+1:Nat):Rat) τ].foldr max 0

structure PrepGates (v : Nat) : Prop where
  tape : tapeCutoff W K c π≤v
  minOrder : 20≤v
  room : K+1≤v
  big : 2^(max 16 (max L W))≤v
  wide : L≤v
  few : 2*m≤v
  income : pairedScaleCutoff K m H 10 8 M ζ τ base weight≤v
  reserve : primaryReserveCutoff K m H 10 L chart γ τ≤v
  guards : bulkGuardCutoff (8*H^2) 20 L tick≤v
  toll : PinToll.tollCutoff (8*H^2) 20 α ρ M bill≤v
  phys : nativeSignedCutoff 4 base (pairCharge (5*K) m weight)≤v
  direct : nativeSignedCutoff 4 base (BulkPulse.levy 24 48 (2*(weight*chart^3)))≤v
  gate : priceLimit 4 24 48 base (2*(weight*chart^3))≤v
  ready : jointPriceLimit 8 W K bill maxRate≤v
  alarm : bulkAlarmCutoff K 8 bill maxRate≤v
  selection : bulkCylinderSampleCutoff (jointPower K+1) coeff 10 π≤v
  protection : terminalProtectionCutoff (jointPower K+1) π≤v
  large : pinReadCutoff H 10 τ≤v
  payment : bulkPaidCutoff K 5 4 H 10 α ρ π μ ((K+1:Nat):Rat) τ≤v

theorem prep_gates (cut : prepHostCutoff c0≤v) : PrepGates c0 v := by
  simp only [prepHostCutoff,List.foldr_cons,List.foldr_nil,Nat.max_le] at cut
  obtain ⟨tape,minOrder,room,big,wide,few,income,reserve,guards,toll,phys,direct,gate,ready,alarm,selection,protection,large,payment,_⟩ := cut
  exact ⟨tape,minOrder,room,big,wide,few,income,reserve,guards,toll,phys,direct,gate,ready,alarm,selection,protection,large,payment⟩

theorem prep_width (B : PrepGates c0 v) :
    L≤logPower v ∧ 16≤v.log2 ∧ W≤(max 2 v.log2)^2 := by
  have p := (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0<20) B.minOrder))).mpr B.big
  rw [Nat.max_le,Nat.max_le] at p
  have step (i : Nat) (h : 1≤i) : v.log2≤(max 2 v.log2)^i := by
    have x := Nat.pow_le_pow_right (by omega : 0<max 2 v.log2) h
    rw [Nat.pow_one] at x
    exact Nat.le_trans (Nat.le_max_right ..) x
  exact ⟨Nat.le_trans p.2.1 (step _ (by decide : 1≤10)),p.1,
    Nat.le_trans p.2.2 (step _ (by decide : 1≤2))⟩

theorem prep_coefficient :
    0<H ∧ terminalMergeMultiplier W K≤H ∧ v.log2.log2+1≤prepLevel W K v := by
  have p : 0<H ∧ terminalMergeMultiplier W K≤H := by
    unfold prepCoeff scaffoldMultiplier terminalScaffoldCoefficient pairedMultiplier
    omega
  have u := Nat.pow_le_pow_right (by omega : 0<v.log2.log2+1) (by decide : 1≤10)
  rw [Nat.pow_one] at u
  exact ⟨p.1,p.2,Nat.le_trans u (Nat.le_mul_of_pos_left _ p.1)⟩

theorem prep_pay (B : PrepGates c0 v) :
    IncomingPrices v H 10 Q 8 M ζ τ ∧ FrozenHubCopies.sparseCut 4 (5*K) (K*m) base weight≤v :=
  paired_scale_fits (prep_coefficient (v:=v) c0).2.1 (by decide) (prep_tolerance c0).1 v B.income

end BHPT.AtomPrep.Decomp.Stage
