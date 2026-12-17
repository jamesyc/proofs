module
public import BHPT.PhysicalJointCalibration
public import BHPT.PhysicalTerminalPayoff

@[expose] public section

namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion
variable {v g K w l n : Nat} {F : Family g}
    (S : Stage F K w l v) (crop : S.Crops) (X : S.uncut.Scaffold v)
    {R : (S.result crop).Expansion} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (offer : BulkHubOffer (T.colors.bulkPaint t scale protect) X.hub)

    {L L' : Fin g→Nat} {exp : Nat} {z C₀ : Rat}
    (cost : (S.result crop).Costed w v L) (ready : S.uncut.Ready L' w v (exp+5) z C₀)
    (fit : Fits n F) (Q : Nat) (low : ∀ h∈X.hub,v≤Q*h.pins)
    (tag : Fin 5) (small : C.jointFloor≤1)

open TerminalMoments
variable (k : Nat) (u : Fin v) (d : Nat) (δ e ε μ : Rat)


variable (M : BulkSelection offer) (U : S.PressureReceipt crop X T t scale protect r D₀ b α α1 rate cap thin offer
  cost ready fit Q low tag small k u d δ e ε μ M)
  {H₀ j₁ : Nat} {uPin : Rat}
  (I : S.IncomingScale crop X T t scale protect r D₀ offer (exp:=exp+5) Q δ e H₀ j₁ uPin)
  {H j Ld c₀ pair : Nat} {bill err : Rat}
  (P : S.PressureScale crop X T t scale protect r D₀ b α offer k δ e ε μ Q H j Ld c₀ pair z bill err)

local notation "load" => thinLoad v Ld
local notation "Stock" => (T.colors.bulkPaint t scale protect)
local notation "gsize" => skeletonPerGuest v w K
local notation "oldWidth" => (X.columnCap*gsize)
local notation "V" => (v:Rat)
variable {A β τ η : Rat} {amp : Nat}
local notation "s" => primaryGain τ
local notation "χ" => primaryBits τ
local notation "shadow" => ((D₀+1)^r+(b+2*(D₀+1)^r))
open SmallMenu
local notation "collect" => captureCost v shadow χ X.columnCap
variable (D : S.ResidualScale crop X (J:=J) (C:=C) t D₀ α Q
    (A:=A) (β:=β) (τ:=τ) (η:=η) (uPin:=uPin) (amp:=amp) (c₀:=c₀) (Ld:=Ld) (H:=H) (j:=j))

variable {a : Rat} (a0 : 0<a) (a1 : a≤C.leaf)

local notation "sep" => (4*(t*(d+1))+2)
local notation "star" => TipPlan.floor a C.δ C.κ J.M
local notation "capM" => terminalCoefficientCap star
local notation "raw" => (J.plan.pre T.colors (fun _=>true))
local notation "degY" => ordinaryDegreeRows T t scale protect r α α1 rate cost
local notation "priY" => S.primaryColumns crop X T t scale protect D₀ cap offer cost ready Q low tag
local notation "pinY" => T.weightedPinPaintMenu a a0 a1 tag D₀ cap offer.unique sep
local notation "dirY" => T.weightedDirectionMenu t scale protect a0 a1 sep
local notation "slotY" => T.weightedSlotMenu t scale protect a0 a1 sep
local notation "tailY" => FrozenOrigins.tailMenu raw capM (T.boxed a0 a1) J.v0 (rosterHome X.hub) sep

local notation "allY" => S.payoffColumns crop X T t scale protect r D₀ α α1 rate cap
  offer cost ready Q low tag d a0 a1


local notation "chart" => (TipBook.Tape.chartRate C.jointFloor)
local notation "marks" => (TipBook.markedSlotNormalizer C)
local notation "coeff" => (3*scaleIndex K c₀ marks H α C.jointFloor chart J.M)
local notation "wide" => (2^(coeff*(v.log2.log2+1)^j):Nat)
local notation "power" => (jointPower K)

include P I D in
set_option maxHeartbeats 2200000 in
theorem payoff_enrollment (v20 : 20≤v) (kv : K+1≤v) (t0 : 0<t)
    (rad : sep≤k) :
    S.PressureBudget crop X (J:=J) (C:=C) t r D₀ α Q k d allY power coeff j wide 3 3 ∧
    2≤coeff ∧ 6≤power+1 ∧ 2*(2*(D₀+1))≤wide ∧ 2*marks≤wide ∧
    0<wide ∧ 2*(D₀+1)≤wide ∧ B.scale*offer.upper≤(wide:Rat) ∧ X.hub.length≤v^3 ∧
    (Q:Rat)*(α^3*C.jointFloor⁻¹)≤(wide:Rat) := by
  have gate : X.gateWidth≤gsize+X.columnCap+3 :=
    Nat.add_le_add_right (Nat.add_le_add D.perGuest (Nat.le_add_left ..)) _
  obtain ⟨base,deg,q,c,cm,hc,pow⟩ :=
    public_width (c:=c₀) (marked:=marks) (α:=α) (ρ:=C.jointFloor)
      (C:=chart) (F:=J.M) P.data D.quota gate
  have pr : 0≤V*J.seat.p := Rat.mul_nonneg Rat.natCast_nonneg (EdgeLaw.Envelope.rate0 J.v0 J.k0 J.m1)
  have prices := joint_width base deg q c pr rate C.joint_floor.1 P.marker
  rw [pow] at prices
  have many := unique_hub_count X.hub X.hub_key_nd (by omega) ready.few
  have jobs := native_jobs_order (v:=v) (S.sound crop)
    (fun i=>Nat.le_trans (J.size i) (by have p:=J.order;omega)) ready.few (by omega)
  have stamped := S.payoff_count crop X T t scale protect r D₀ α α1 rate cap offer cost ready
    Q low tag d a0 a1 (by omega)
  have far : sep+sep≤X.bound.radius := by
    rw [←I.radius]
    have d₁ := P.rank
    omega
  have deg₂ : 2*(D₀+1)≤wide := by have z₁ := prices.rad;omega
  have admissible := S.payoff_eligible crop X T t scale protect r D₀ α α1 rate cap offer
    cost ready Q low tag d a0 a1 far prices.bill prices.paint prices.base prices.wo prices.wg
    prices.room deg₂ (by have z₁ := prices.marks;omega)
  have limit := Nat.le_trans P.data.rad (Nat.mul_le_mul_right _ hc)
  have rate₁ := Nat.le_mul_of_pos_left (d+1) t0
  have rate₂ := Nat.le_mul_of_pos_right t (by omega : 0<d+1)
  have rad' := P.rank
  exact ⟨⟨by omega,kv,jobs,mixed_size v20 stamped many,by omega,rad,far,prices.board,
    prices.spoke,prices.degree,prices.interior,prices.primary,prices.pair,prices.spine,prices.link,
    prices.wo,prices.wg,admissible,prices.low,prices.atoms,prices.quota,by omega,by omega,Nat.le_refl _⟩,
    cm,by unfold jointPower;omega,prices.rad,prices.marks,by have z₁ := prices.low;omega,
    deg₂,prices.norm,many,prices.weight⟩

end BHPT.AtomPrep.Decomp.Stage
