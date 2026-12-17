module
public import BHPT.PhysicalLeafCutoff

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

theorem protect : C.ρ<1 := U.prices.rho.symm ▸ (original_ranges c0).x1

theorem positive : 0<C.ρ := U.prices.rho.symm ▸ (original_ranges c0).x0

theorem floor_le_one : C.jointFloor≤1 := by rw [U.prices.floor];exact (prep_first c0).norm

theorem leaf : prepLeafMin c≤C.leaf := Rat.le_trans
  (prep_star_ranges (original_ranges c0)).2.1 U.prices.leaf

theorem rate : (v:Rat)*J.seat.p≤α := by
  change (v:Rat)*EdgeLaw.Envelope.rate v J.κ J.M≤α
  rw [EdgeLaw.Envelope.exact_amp J.v0,U.kappa,U.upper]
  exact Rat.le_refl

theorem active : ∀ h∈X.hub,0<h.pins := by
  intro h hi
  have pay := U.low h hi
  apply Nat.lt_of_not_ge
  intro hz
  rw [Nat.eq_zero_of_le_zero hz,Nat.mul_zero] at pay
  exact Nat.not_le_of_gt J.v0 pay

theorem roster_cap : ∀ x,(rosterIncidence X.hub x).length≤Q := by rw [←U.degree];exact X.bound.fixedRoom

noncomputable def actualOffer : BulkHubOffer (T.colors.bulkPaint t B.scale U.protect) X.hub :=
  B.offer T.colors t U.protect J.v0 (Rat.le_trans (by decide) J.m1) U.active

theorem bit_scale : π≤ζ ∧ π≤C.ζ := by
  have h := (prep_draw («K»:=K) c0).2.1
  have y := (prep_inflation c0).1
  rw [U.prices.zeta]
  simp only [Rat.div_def] at h
  grind only

theorem incoming (G : PrepGates c0 v) :
    S.IncomingScale crop X T t B.scale U.protect r Q U.actualOffer (exp:=8) Q π π H 10 τ := by
  obtain ⟨z,_,_,z1,_,_,fee⟩ := prep_inflation c0
  obtain ⟨p,b,_⟩ := prep_draw («K»:=K) c0
  have c8 : π≤C.ζ/8 := by rwa [U.prices.zeta]
  have hi := prep_coefficient (v:=v) c0
  refine ⟨U.degree.symm,rfl,U.old,U.mask,U.depth,rfl,rfl,Rat.le_refl,U.hosts,
    ?_,U.poly,hi.1,?_,?_,p,c8,Rat.le_of_lt p,c8,(prep_tolerance c0).1,?_,?_,?_⟩
  · rw [U.a,U.degree];exact Nat.le_refl _
  · rwa [U.prices.zeta]
  · rwa [U.prices.zeta]
  · exact Rat.le_trans U.bit (Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_right U.bit_scale.2 (Rat.le_of_lt (Rat.inv_pos.mpr (by decide))))
      Rat.natCast_nonneg)
  · rwa [U.prices.zeta,U.upper,U.prices.rho]
  · rw [U.upper,U.prices.zeta]
    exact (prep_pay c0 G).1

theorem residual (G : PrepGates c0 v) :
    S.ResidualScale crop X (J:=J) (C:=C) t Q α Q
      (uPin:=τ) («H»:=H) (j:=10) (Ld:=L) (c₀:=m) («A»:=A) (β:=γ) («τ»:=τ)
      (η:=τ) (amp:=matchingNat α) := by
  have f := prep_first c0
  obtain ⟨a,_,_,_,_,_,limit⟩ := prep_tolerance c0
  obtain ⟨_,cost,_,_,_,_,budget,_⟩ := prep_envelope c0
  refine ⟨(original_ranges c0).stock,Rat.le_trans U.prices.leaf C.leaf_le,
    (prep_gamma_budget c0).1,?_,a,?_,?_,Rat.le_refl,Rat.le_refl,(matchingNat_spec _).2,
    budget,cost,?_,?_,?_,Nat.le_of_eq U.perGuest⟩
  · rw [U.prices.eps];exact f.reserve
  · rwa [U.prices.floor,U.upper]
  · rw [U.prices.zeta];exact (prep_inflation c0).2.2.1
  · unfold skeletonPerGuest;omega
  · exact Rat.le_trans U.dyad (Rat.mul_le_mul_of_nonneg_right U.bit_scale.2 Rat.natCast_nonneg)
  · rw [U.prices.floor];exact G.reserve

end SourceTape
end BHPT.AtomPrep.Decomp.Stage
