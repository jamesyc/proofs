module
public import BHPT.PhysicalHubBudget
public import BHPT.SolStageTerminalTicks

@[expose] public section

namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion
variable {g K w l n : Nat} {F : Family g}
    (S : Stage F K w l (hostOrder n)) (crop : S.Crops) (X : S.uncut.Scaffold (hostOrder n))
    {R : (S.result crop).Expansion} {J : TipBook R X n}
    {B : NativeBank (hostOrder n) g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : ((hostOrder n):Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (offer : BulkHubOffer (T.colors.bulkPaint t scale protect) X.hub)

    {L L' : Fin g→Nat} {exp : Nat} {z C₀ : Rat}
    (cost : (S.result crop).Costed w (hostOrder n) L) (ready : S.uncut.Ready L' w (hostOrder n) (exp+5) z C₀)
    (fit : Fits n F) (Q : Nat) (low : ∀ h∈X.hub,(hostOrder n)≤Q*h.pins)
    (tag : Fin 5) (small : C.jointFloor≤1)

open TerminalMoments
variable (k : Nat) (u : Fin (hostOrder n)) (d : Nat) (δ e ε μ : Rat)


variable (M : BulkSelection offer) (U : S.PressureReceipt crop X T t scale protect r D₀ b α α1 rate cap thin offer
  cost ready fit Q low tag small k u d δ e ε μ M)
  {H₀ j₁ : Nat} {uPin : Rat}
  (I : S.IncomingScale crop X T t scale protect r D₀ offer (exp:=exp+5) Q δ e H₀ j₁ uPin)

  {H j Ld c₀ pair : Nat} {bill err : Rat}
open SmallMenu PinSample

variable {β τ η : Rat} {amp : Nat} {a : Rat} (a0 : 0<a)
variable (pos : 0<τ)

local notation "v" => hostOrder n
local notation "V" => ((hostOrder n):Rat)
local notation "load" => thinLoad (hostOrder n) Ld
local notation "Chart" => (TipBook.Tape.chartRate C.jointFloor)
local notation "Stock" => (T.colors.bulkPaint t scale protect)
local notation "h" => (4*(t*(d+1))+2)
local notation "degreeCap" => (reserve β (hostOrder n))
local notation "payQ" => (dyadicScale (hostOrder n) 3 (τ*V) (Rat.mul_pos pos (Rat.natCast_pos.mpr J.v0)))
local notation "p₀" => (2*Chart^4/((hostOrder n):Rat))
local notation "guest" => skeletonPerGuest (hostOrder n) w K
local notation "oldWidth" => (X.columnCap*guest:Nat)
local notation "edge" => (oldWidth+1)
local notation "slot" => (guest+(X.bound.fixedDegree+1)^X.bound.radius)
local notation "rail" => railWidth (hostOrder n) w K l r D₀ pair load load
local notation "shadow" => ((D₀+1)^r+(b+2*(D₀+1)^r):Nat)
local notation "tollV" => signedToll (hostOrder n) rail slot edge D₀ b r Chart α δ e p₀ z bill err


local notation "collect" => captureCost (hostOrder n) shadow (primaryBits τ) X.columnCap

local notation "farCost" => ((((D₀+1)^(h+h):Nat)):Rat)
local notation "aStar" => TipPlan.floor a C.δ C.κ J.M
local notation "κStar" => C.κ/20
local notation "capM" => terminalCoefficientCap aStar
local notation "norm" => (TipBook.markedSlotNormalizer C:Rat)
local notation "clipBill" => (2*(C.κ/20)⁻¹)*((hostOrder n):Rat)⁻¹
local notation "rowFe" => roleError K α C.jointFloor δ e ε μ
local notation "ticket" => C.jointFloor⁻¹*(C.jointFloor⁻¹*α)
local notation "surcharge" => BulkDemand.publicCap K α C.jointFloor δ e μ+ticket
local notation "bias" => 2*C.ε*C.stock⁻¹


include cap J in
/-- The real slot and host round errors fit the same inflation budget
that was already needed for allocating the pins. -/
theorem terminal_dyadic_ticks (few : g≤2*v) (Q0 : 0<Q)
    (bits : ((48*(D₀+1)*Q:Nat):Rat)≤C.ζ*((2^t:Nat):Rat)) :
    (X.hub.length:Rat)*V⁻¹*(1/((2^t:Nat):Rat))≤C.ζ ∧
    (∀ i,((TipBook.Tape.slotPinHubs X i).length:Rat)*(1/((2^t:Nat):Rat))≤C.ζ) := by
  have full := Nat.le_trans (bulk_roster_length X.hub X.hub_key_nd D₀ cap)
    (Nat.mul_le_mul_left _ few)
  have fromQ : 2*(D₀+1)≤48*(D₀+1)*Q := by
    calc
      2*(D₀+1)≤48*(D₀+1) := Nat.mul_le_mul_right _ (by decide)
      _ = 48*(D₀+1)*1 := by rw [Nat.mul_one]
      _ ≤ _ := Nat.mul_le_mul_left _ Q0
  let U := ((2^t:Nat):Rat)
  have U0 : 0<U := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
  have b2 : ((2*(D₀+1):Nat):Rat)≤C.ζ*U := Rat.le_trans (Rat.natCast_le_natCast.mpr fromQ) bits
  have v0 : 0<V := Rat.natCast_pos.mpr J.v0
  have f : (X.hub.length:Rat)≤(((2*(D₀+1):Nat):Rat))*V := by
    rw [←Rat.natCast_mul]
    exact Rat.natCast_le_natCast.mpr (by
      simpa only [←Nat.mul_assoc,Nat.mul_comm (D₀+1) 2] using full)
  have divide : (X.hub.length:Rat)*V⁻¹≤(((2*(D₀+1):Nat):Rat)) := by
    have z := Rat.mul_le_mul_of_nonneg_right f (Rat.le_of_lt (Rat.inv_pos.mpr v0))
    simpa only [Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt v0),Rat.mul_one] using z
  have result : (((2*(D₀+1):Nat):Rat))*U⁻¹≤C.ζ := by
    have z := Rat.mul_le_mul_of_nonneg_right b2 (Rat.le_of_lt (Rat.inv_pos.mpr U0))
    simpa only [Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt U0),Rat.mul_one] using z
  constructor
  · simp only [Rat.div_def,Rat.one_mul]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right divide (Rat.le_of_lt (Rat.inv_pos.mpr U0))) result
  · intro i
    have c : (TipBook.Tape.slotPinHubs X i).length≤2*(D₀+1) := by
      rw [TipBook.Tape.slot_pin_hubs_count]
      exact Nat.le_trans (cap _) (by omega)
    simp only [Rat.div_def,Rat.one_mul]
    exact Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr c) (Rat.le_of_lt (Rat.inv_pos.mpr U0))) result

include I in
/-- Only the fixed pre-sampling guard cutoff is charged for direction reads. -/
theorem terminal_direction_guard
    (guard : bulkGuardCutoff (5*(6*H₀)^2) (2*j₁) J.M C.ζ≤v) (y : Fin v) :
    BulkHubOffer.incomingGuardFee X.skeletonEdges X.occupied J.book.pin.exceptional r D₀ J.M y≤C.ζ/4*V := by
  obtain ⟨_,rows,fd,rad,wid,os⟩ := X.source_calibration_poly J.book I.Ebound H₀ j₁ I.H0 I.poly
  have geo := X.pin_guard_geometry _ _ rows os
  have M0 := Rat.le_trans (by decide : (0:Rat)≤1) J.m1
  have inv := guard_fee_at_cutoff (6*H₀) j₁ (Nat.mul_pos (by decide) I.H0)
    J.M C.ζ M0 I.z0 D₀ r X.skeletonEdges X.occupied J.book.pin.exceptional guard
    ⟨I.degree.symm ▸ fd,I.radius.symm ▸ rad,I.degree.symm ▸ wid,geo.1,geo.2⟩ y
  refine Rat.le_trans ?_ inv
  have u : (0:Rat)≤BulkHubOffer.incomingGuardFee X.skeletonEdges X.occupied J.book.pin.exceptional r D₀ J.M y :=
    Rat.mul_nonneg M0 Rat.natCast_nonneg
  simpa only [Rat.one_mul] using
    Rat.mul_le_mul_of_nonneg_right (show (1:Rat)≤1+C.ζ from by have z := C.ζ0; grind only) u

open Scaffold.Price
include U I in
/-- Bound the true slot rejection term by fixed costs of skeleton, near ball and exceptional vertices.
No observation or upper bound on the realized signed row is needed. -/
theorem terminal_slot_guard (γ : Rat)
    (pre : J.M*bias≤γ/16)
    (finite : J.M*((guest+oldWidth+(D₀+1)^r+J.a+2:Nat):Rat)≤γ*V/16) :
    J.M*(bias*V+1+(M.guardCap D₀ oldWidth guest:Rat))≤γ*V/8 := by
  have M0 := Rat.le_trans (by decide : (0:Rat)≤1) J.m1
  have geom : M.guardCap D₀ oldWidth guest≤guest+oldWidth+(D₀+1)^r+J.a+1 := by
    rw [BulkSelection.guardCap,U.radius,I.depth,U.marked]
    exact Nat.add_le_add_right (Nat.add_le_add_left J.book.pin.exceptional_bound _) _
  have z := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (Nat.succ_le_succ geom)) M0
  simp only [Nat.succ_eq_add_one,Rat.natCast_add,Rat.natCast_ofNat] at z finite
  rw [Rat.add_comm _ (1:Rat)] at z
  have bz := Rat.mul_le_mul_of_nonneg_right pre (Rat.natCast_nonneg (a:=v))
  simp only [Rat.div_def] at *
  grind only

end BHPT.AtomPrep.Decomp.Stage
