module
public import BHPT.PhysicalLeafIncoming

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
set_option maxHeartbeats 850000


theorem quota : 0<Q := by
  have u := U.sc.cover
  have p : 0<hubQuota W K v := by
    apply Nat.lt_of_not_ge
    intro z
    rw [Nat.eq_zero_of_le_zero z,Nat.mul_zero] at u
    exact Nat.not_le_of_gt J.v0 u
  exact Nat.mul_pos (by decide) p

theorem actual_pressure (G : PrepGates c0 v) :
    S.PressureScale crop X T t B.scale U.protect r Q D α U.actualOffer k π π π μ
      Q H 10 L m pair bill bill bill := by
  have f := prep_first c0
  obtain ⟨_,_,rich,high,tariff,width,_,later,_⟩ := prep_envelope c0
  obtain ⟨b0,b1,bs,_⟩ := prep_bill c0
  obtain ⟨_,_,_,z1,excess,inflate,_⟩ := prep_inflation c0
  obtain ⟨_,_,pin,bs1,fine,_⟩ := prep_draw («K»:=K) c0
  obtain ⟨lg,big,cheap⟩ := prep_width c0 G
  have debit : π≤PinToll.precision α C.jointFloor (B.bank.scale*U.actualOffer.upper) bill := by
    change π≤PinToll.precision α C.jointFloor (B.bank.scale*J.M) bill
    rwa [U.prices.floor,B.scale,U.prices.rho,U.prices.zeta,U.upper]
  have bills : bill≤bankTick (TipBook.Tape.chartRate C.jointFloor) α C.jointFloor C.ε A₀ := by
    rwa [U.prices.floor,U.prices.eps]
  have draw : π≤drawTick (TipBook.Tape.chartRate C.jointFloor) α C.jointFloor μ C.ε A₀ K := by
    rwa [U.prices.floor,U.prices.eps]
  have amount : 0<pair := Nat.mul_pos (by have h := U.sc.room;omega) (Nat.pow_pos (by decide))
  have r2 : 2*k≤r := by rw [U.radius,Nat.two_mul];exact Nat.le_refl _
  have order := prep_meter c0 ζ z1
  refine ⟨?_,by decide +kernel,?_,?_,?_,rich,high,?_,amount,by decide,later,r2,
    b0,bills,b0,b1,bills,b0,bills,?_,?_,Rat.le_trans U.price debit,?_,debit,debit,
    draw,draw,draw,?_,G.wide,lg,U.sc,big,G.few,cheap,?_,?_,?_,?_,?_,?_⟩
  · rw [U.prices.eps,U.prices.kappa];exact f.align
  · rw [U.prices.floor];exact order.1
  · change 3+2*(B.bank.scale*J.M)≤(m:Rat)
    rw [B.scale,U.prices.rho,U.prices.zeta,U.upper];exact order.2
  · rwa [U.prices.floor,U.prices.eps,U.upper]
  · rwa [U.prices.floor,U.prices.eps]
  · rwa [U.prices.zeta,U.prices.floor,U.prices.eps,U.upper]
  · rwa [U.prices.zeta,U.prices.floor,U.upper]
  · rw [U.prices.floor,U.upper,U.prices.eps];exact Rat.le_trans U.price bs1
  · rw [U.a];exact U.guard
  · rw [U.prices.floor,U.upper,U.prices.eps];exact G.guards
  · rw [U.prices.floor,U.upper];exact G.toll
  · rw [U.prices.floor,U.upper,U.prices.eps];exact G.phys
  · rw [U.prices.floor,U.upper,U.prices.eps];exact G.direct
  · rw [U.prices.floor,U.upper,U.prices.eps];exact (prep_pay c0 G).2
  · rw [U.prices.floor,U.upper,U.prices.eps];exact G.gate

end SourceTape
end BHPT.AtomPrep.Decomp.Stage
