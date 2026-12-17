module
public import BHPT.PhysicalInstalledTests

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

local notation "st" => BulkGauge.state Stock M.d M.k M.ω
local notation "G" => rawTerminalGraph Stock st M.σ 1
local notation "slots" => rawTerminalSlots Stock st M.σ 1
local notation "tests" => S.installedTests crop X T a0 a1 M.k slots G
local notation "W" => M.namedStock I.mask
variable (pos : 0<τ)
local notation "credit" => Rat.mul_pos pos (Rat.natCast_pos.mpr J.v0)
local notation "payQ" => dyadicScale v 3 (τ*V) credit
local notation "alarms" => T.weightedPinAlarms a0 a1 slots W G payQ payQ

structure ReadyToMatch : Prop where
  jump : (payQ).scale*4≤1/2
  burnD : 32*(payQ).scale*(payQ).scale*(X.hub.length:Rat)≤1/2
  burnS : 32*(payQ).scale*(payQ).scale*V≤1/2
  testJ : ∀ y,J.terminalCensus C M.k y ⊆ tests y
  testI : ∀ y,T.weightedTerminalCensus a0 a1 slots G y ⊆ tests y
  ink : ∀ Y∈pinY,Y.Read Stock M.d M.k M.ω M.σ δ e
  direction : ∀ Y∈dirY,Y.Read Stock M.d M.k M.ω M.σ δ e
  slot : ∀ Y∈slotY,Y.Read Stock M.d M.k M.ω M.σ δ e
  tail : ∀ Y∈tailY,Y.Read Stock M.d M.k M.ω M.σ δ e
  gain : 0<s
  bound : α≤(amp:Rat)
  size : 3*s*amp*((X.bound.fixedDegree+1)^r+X.columnCap)≤v
  residual : (reserve β v:Rat)≤β*V
  prim : ∃ fee : Rat, S.PrimarySettlement crop X T t scale protect r D₀ b α α1 rate cap thin offer cost ready fit Q low
      tag small k u d δ e ε μ M U I (Ld:=Ld) (pair:=pair) (err:=err) (bill:=bill)
      tests (alarms jump jump burnD burnS) χ fee ∧
    BulkBoard.residualFee g v w J.a D₀ oldWidth load collect s α δ e η fee uPin C≤(reserve β v:Rat)

set_option maxHeartbeats 2500000 in
include P D in
theorem terminal_payoff
    (aligned : M.p=M.q) (feeOne : C.jointFloor⁻¹*α≤C₀) (feeTwo : C.jointFloor⁻¹*α^2≤C₀)
    (history : SkeletalHistory v g 1)
    (bills : history.map Prod.fst=S.nonhubDegreeBills)
    (chron : X.skel=(history.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse)
    (skelLedger : ∀ y,(labelMultiplicity (history.charge 0) y:Rat)≤(7/(w:Rat))*(v:Rat)+1)
    (large : bulkAlarmCutoff K (exp+5) err C₀≤v)
    (helmet : ∀ y,X.oldPaid (S.uncut.tariff [Hop.both]) [y]≤2329*v)
    (v6 : 6≤v) (exp3 : 3≤exp) (τ1 : τ≤1)
    (cover : v.log2.log2+1≤H*(v.log2.log2+1)^j) (big : pinReadCutoff H j τ≤v)
    (read : ∀ q∈allY,q.Read Stock M.d M.k M.ω M.σ δ e) :
    S.ReadyToMatch crop X T t scale protect r D₀ b α α1 rate cap thin offer
      cost ready fit Q low tag small k u d δ e ε μ M U I (Ld:=Ld) (pair:=pair)
      (err:=err) (bill:=bill) (β:=β) (η:=η) (amp:=amp) a0 a1 pos := by
  have count := Nat.le_trans (bulk_roster_length X.hub X.hub_key_nd D₀ cap)
    (Nat.mul_le_mul_left _ ready.few)
  have count' : v≤(D₀+1)*(2*v) :=
    Nat.le_trans (by omega : v≤2*v) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  obtain ⟨step,burnD⟩ := one_temperature J.v0 pos τ1 cover P.data.degree count big
  have burnS := (one_temperature J.v0 pos τ1 cover P.data.degree count' big).2
  have budget := T.weighted_pin_alarm_sixteenth a0 a1 slots G W 3 P.big (weighted_test_count ready.few v6)
    (τ*V) credit step burnD burnS
  obtain ⟨width,plain,testJ,testI⟩ := S.installed_tests_count crop X T a0 a1 M.k slots G exp3 v6 ready.few
  obtain ⟨y₁,y₂,y₃,y₄,y₅,y₆⟩ := S.payoff_extract crop X T t scale protect r D₀ α α1 rate cap
    offer cost ready Q low tag d δ e a0 a1 M read
  obtain ⟨fee,prim,gain,bound,size,store,limit⟩ := S.settled_reserve crop X T t scale protect r D₀ b α α1 rate cap
    thin offer cost ready fit Q low tag small k u d δ e ε μ M U I P D tests
    (alarms step step burnD burnS) aligned plain feeOne feeTwo history bills chron skelLedger
    width large y₁ y₂ (Rat.le_trans budget (by decide +kernel)) helmet
  exact ⟨step,burnD,burnS,testJ,testI,y₃,y₄,y₅,y₆,gain,bound,size,limit,fee,prim,store⟩

end BHPT.AtomPrep.Decomp.Stage
