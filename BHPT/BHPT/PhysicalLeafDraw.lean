module
public import BHPT.PhysicalLeafPressure

@[expose] public section
namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion TerminalMoments SmallMenu PinSample
variable {g n c v : Nat} {F : Family g}

variable {c0 : 0<c}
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

namespace SourceTape
variable {S : Stage F (prepAtoms c0) (prepWidth c0) 1 v} {X : S.uncut.Scaffold v} {crop : S.Crops}
    {R : (S.result crop).Expansion} {J : TipBook R X n}
    {C : SColorScale} {B : X.SourceDegreeBank J.book C} {T : TipBook.Tape J B.bank C}
    {Z : PocketMerge} (U : S.SourceTape X crop (J:=J) (B:=B) T Z c (prepDraw c0 (prepAtoms c0)) (prepEps c0) (prepZeta c0))
local notation "r" => X.bound.radius
local notation "t" => Z.steps
local notation "d" => Z.reach
local notation "k" => prepRadius Z
local notation "small" => (S.costed crop (Nat.le_refl 1))
local notation "pow" => (2^Z.steps:Nat)
local notation "formal" => ((Q:Nat):Rat)

include c0 U
set_option maxHeartbeats 1800000


local notation "tag" => (0:Fin 5)

theorem quote_rates :
    C.jointFloor⁻¹*α≤maxRate ∧ C.jointFloor⁻¹*α^2≤maxRate ∧ 0≤maxRate := by
  have x : 0≤weight := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (prep_first c0).floor))
    (Rat.le_trans (by decide) (original_ranges c0).amp)
  rw [U.prices.floor,Rat.max_def]
  split <;> grind only

theorem public_ledger (G : PrepGates c0 v) (s : NormalStock n F) :
    S.uncut.Ready (fun i => (S.plans i).lowCut) W v (3+5) bill maxRate := by
  have q := (prep_envelope c0).1
  refine ⟨G.ready,by omega,U.quote_rates.2.2,S.uncut_costed (Nat.le_refl _),?_,
    S.uncut_cap,S.uncut_sound.no_hub,?_⟩
  · intro i
    exact Nat.le_trans (s.order i) (by rw [J.order];omega)
  · rw [J.order];exact s.upper

theorem paid_size (G : PrepGates c0 v) :
    bulkPaidCutoff K 5 4 H 10 α C.jointFloor π μ ((K+1:Nat):Rat) τ≤v ∧
    BulkSizes v H 10 Q (D+2*(Q+1)^r) r 0 0 := by
  have sizes := U.guard
  refine ⟨?_,sizes.degree,Nat.add_le_add_right sizes.mask _,sizes.rad,Nat.zero_le _,sizes.pos⟩
  rw [U.prices.floor];exact G.payment

theorem sparse : pair*v.log2^3≤v := by
  have e := Nat.pow_le_pow_left (Nat.le_max_right 2 v.log2) 3
  have f := Nat.pow_le_pow_right (by omega : 0<max 2 v.log2) (by decide : 3≤10)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans e f)) U.sc.sparse

theorem sample_budget (G : PrepGates c0 v) :
    bulkCylinderSampleCutoff (jointPower K+1)
      (3*scaleIndex K m (TipBook.markedSlotNormalizer C) H α C.jointFloor
        (TipBook.Tape.chartRate C.jointFloor) J.M) 10 π≤v := by
  rw [U.prices.floor,U.prices.marks,U.upper]
  exact G.selection

theorem full_draw (G : PrepGates c0 v) (s : NormalStock n F) (fit : Fits n F) :
    ∃ Y : BulkSelection U.actualOffer,
      ∃ MR : S.MarkedReceipt crop X T t B.scale U.protect r Q D α (original_ranges c0).amp U.rate U.roster_cap
        U.thin U.actualOffer small (U.public_ledger G s) fit Q U.low tag U.floor_le_one k (⟨0,J.v0⟩ : Fin v)
        d π π π μ Z.keep Y,
      S.ReadyToMatch crop X T t B.scale U.protect r Q D α (original_ranges c0).amp U.rate U.roster_cap
        U.thin U.actualOffer small (U.public_ledger G s) fit Q U.low tag U.floor_le_one k (⟨0,J.v0⟩ : Fin v)
        d π π π μ Y MR.base (U.incoming G) (Ld:=L) («pair»:=pair) (err:=bill) («bill»:=bill)
        (β:=γ) (η:=τ) (amp:=matchingNat α) (prep_star_ranges (original_ranges c0)).1 U.leaf (prep_tolerance c0).1 := by
  obtain ⟨available,bounds⟩ := U.paid_size G
  have test := Nat.le_trans (Nat.le_max_left _ _) available
  obtain ⟨history,bills,chron,charges⟩ := U.history
  obtain ⟨p,_,_,_,_,sl,_⟩ := prep_draw («K»:=K) c0
  have slack : μ+rowError K α C.jointFloor π π+π≤1 := by rwa [U.prices.floor]
  have gains : 1-π≤((2^t:Nat):Rat)*Z.lo^t := by
    have g := Z.gain
    have z := U.loss
    grind only
  exact S.select_for_matching crop X T t B.scale U.protect r Q D α (original_ranges c0).amp U.rate U.roster_cap
    U.thin U.actualOffer (exp:=3) small (U.public_ledger G s) fit Q U.low tag U.floor_le_one k (⟨0,J.v0⟩ : Fin v)
    d π π π μ (U.incoming G) (U.actual_pressure G) (U.residual G) (prep_star_ranges (original_ranges c0)).1 U.leaf
    G.minOrder G.room Z.steps_pos (Nat.le_refl _) p slack ⟨H,10,0,0,test,bounds⟩
    Z.keep Z.lo U.positive (U.sample_budget G) G.protection Z.keep_low Z.keep_high Z.lo_pos Z.lo_fit gains
    (B.book_ideal_symmetric T.colors T.stock_exact) U.quote_rates.1 U.quote_rates.2.1 history
    bills chron charges G.alarm U.helmet (by decide) (prep_tolerance c0).2.2.1
    (prep_coefficient (v:=v) c0).2.2 G.large

end SourceTape
end BHPT.AtomPrep.Decomp.Stage
