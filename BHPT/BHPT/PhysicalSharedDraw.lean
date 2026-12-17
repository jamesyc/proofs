module
public import BHPT.PhysicalPayoffEnrollment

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

/- No preselected paint, weighted injection, anchor transcript, pressure
or terminal census is hypothesized. Both honest stock sheets, all read
columns, and all pressure conclusions are obtained simultaneously. -/
set_option maxHeartbeats 4000000 in
include P D in
theorem select_for_matching (v20 : 20≤v) (kv : K+1≤v) (t0 : 0<t)
    (rad : sep≤k) (eps : 0<ε) (slack : μ+rowError K α C.jointFloor δ e+ε≤1)
    (sizes : ∃ A h n d,bulkTestCutoff K 5 A h α C.jointFloor ε≤v ∧
      BulkSizes v A h D₀ (b+2*(D₀+1)^r) r n d)
    (p₀ lo : Rat) (keep0 : 0<C.ρ)
    (draw : bulkCylinderSampleCutoff (power+1) coeff j δ≤v)
    (stock : terminalProtectionCutoff (power+1) δ≤v)
    (p0 : 0≤p₀) (p1 : p₀≤1) (lo0 : 0≤lo)
    (lo1 : lo≤((1:Rat)/2)*(p₀-2*p₀^(d+1)))
    (gain : 1-e≤((2^t:Nat):Rat)*lo^t)
    (sym : ∀ x y,T.colors.ideal x y=T.colors.ideal y x)
    (feeOne : C.jointFloor⁻¹*α≤C₀) (feeTwo : C.jointFloor⁻¹*α^2≤C₀)
    (history : SkeletalHistory v g 1)
    (bills : history.map Prod.fst=S.nonhubDegreeBills)
    (chron : X.skel=(history.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse)
    (skelLedger : ∀ y,(labelMultiplicity (history.charge 0) y:Rat)≤(7/(w:Rat))*(v:Rat)+1)
    (large : bulkAlarmCutoff K (exp+5) err C₀≤v)
    (helmet : ∀ y,X.oldPaid (S.uncut.tariff [Hop.both]) [y]≤2329*v)
    (exp3 : 3≤exp) (τ1 : τ≤1)
    (cover : v.log2.log2+1≤H*(v.log2.log2+1)^j) (big : pinReadCutoff H j τ≤v) :
    ∃ M : BulkSelection offer,
    ∃ MR : S.MarkedReceipt crop X T t scale protect r D₀ b α α1 rate cap thin offer
      cost ready fit Q low tag small k u d δ e ε μ p₀ M,
    S.ReadyToMatch crop X T t scale protect r D₀ b α α1 rate cap thin offer
      cost ready fit Q low tag small k u d δ e ε μ M MR.base I (Ld:=Ld) (pair:=pair)
      (err:=err) (bill:=bill) (β:=β) (η:=η) (amp:=amp) a0 a1 D.small := by
  obtain ⟨paid,c2,p6,r2,norm,n0,dc,budget,hubs,weight⟩ :=
    S.payoff_enrollment crop X T t scale protect r D₀ b α α1 rate cap offer
      cost ready Q low tag k d δ e ε μ I P D a0 a1 v20 kv t0 rad
  obtain ⟨M,MR,read⟩ := S.sampled_marked_pressure crop X T t scale protect r D₀ b α α1 rate cap thin
    offer cost ready fit Q low tag small k u d δ e ε μ power coeff j wide 3 allY eps P.positive slack
    sizes paid I p₀ lo c2 p6 keep0 draw stock r2 norm t0 p0 p1 lo0 lo1 gain sym n0 dc budget hubs weight
  exact ⟨M,MR,S.terminal_payoff crop X T t scale protect r D₀ b α α1 rate cap thin offer
    cost ready fit Q low tag small k u d δ e ε μ M MR.base I P D a0 a1 D.small
    (MR.slot.trans MR.edge.symm) feeOne feeTwo history bills chron skelLedger large helmet
    (by omega) exp3 τ1 cover big read⟩

end BHPT.AtomPrep.Decomp.Stage
