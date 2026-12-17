module
public import BHPT.PhysicalFinalPrice
public import BHPT.PhysicalGuardGeometry
public import BHPT.PhysicalIncoming

@[expose] public section

/-! A pre-draw fee schedule shared by leaf/slot and physical-edge
pressure. All rate decisions are made before the bank tape is sampled;
the only post-draw data are the labels of the realized snapshot. -/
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


open Scaffold.Price
variable (k : Nat) (δ e ε μ : Rat) (Q H j Ld c₀ pair : Nat) (z bill err : Rat)
local notation "guest" => skeletonPerGuest v w K
local notation "old" => (X.columnCap*guest)
local notation "edge" => (old+1)
local notation "slot" => (guest+(X.bound.fixedDegree+1)^X.bound.radius)
local notation "A₀" => (8+loadMultiple c₀+loadMultiple c₀)
local notation "ρ" => C.jointFloor
local notation "chart" => (TipBook.Tape.chartRate C.jointFloor)
local notation "tick" => structureTick chart α ρ J.M C.ε c₀
local notation "fine" => drawTick chart α ρ μ C.ε A₀ K
local notation "bank" => bankTick chart α ρ C.ε A₀
local notation "base" => pressureTick chart α ρ J.M C.ε c₀
local notation "weight" => (ρ⁻¹*α)
local notation "load" => thinLoad v Ld
local notation "rail" => railWidth v w K l r D₀ pair load load
local notation "shadow" => ((D₀+1)^r+(b+2*(D₀+1)^r))
local notation "pin" => PinToll.precision α ρ (B.scale*offer.upper) bill
local notation "dyad" => ((Q:Rat)/((2^t:Nat):Rat))

structure PressureScale : Prop where
  align : C.ε≤C.κ
  positive : 0<μ
  chart_rate : 2*chart^4≤(c₀:Rat)
  marker : 3+2*(B.scale*offer.upper)≤(c₀:Rat)
  width : thinFactor tick (linkFactor α ρ μ) C.ε≤Ld
  rich : (8+loadMultiple c₀)*Ld≤w
  high : 10*Ld*Ld≤w
  tariff : slotStructuralTariff α ρ μ (BulkBoard.edgePrecision C.ε α ρ A₀/2)≤w
  quota : 0<pair
  small : 0<l
  later : w≤K
  rank : 2*k≤r
  z0 : 0<z
  zs : z≤bank
  b0 : 0<bill
  b1 : bill≤1
  bs : bill≤bank
  err0 : 0<err
  errs : err≤bank
  excess : C.ζ≤tick
  inflate : C.ζ*(α^3*ρ⁻¹*J.M)≤bill/4
  ps : dyad≤pin
  bd : dyad≤base
  δs : δ≤pin
  es : e≤pin
  fd : δ≤fine
  fe : e≤fine
  fs : ε≤fine
  data : GuardScale v w K D₀ b J.a X.columnCap r (H*(v.log2.log2+1)^j)
  wide : Ld≤v
  lg : Ld≤logPower v
  sc : AnchorScale w K v
  big : 16≤v.log2
  few : 2*c₀≤v
  cheap : w≤(max 2 v.log2)^2
  guards : bulkGuardCutoff (8*H^2) (2*j) Ld tick≤v
  toll : PinToll.tollCutoff (8*H^2) (2*j) α ρ J.M bill≤v
  phys : nativeSignedCutoff 4 base (pairCharge (5*K) c₀ weight)≤v
  direct : nativeSignedCutoff 4 base (BulkPulse.levy 24 48 (2*(weight*chart^3)))≤v
  pins : FrozenHubCopies.sparseCut 4 (5*K) (K*c₀) base weight≤v
  gate : priceLimit 4 24 48 base (2*(weight*chart^3))≤v


local notation "row" => (base*rowSlope chart)
local notation "fee" => (base*marginSlope chart α ρ J.M c₀)
local notation "V" => (v:Rat)
local notation "Λ" => (2*chart^4/V)

variable (M : BulkSelection offer) (P : S.PressureScale crop X T t scale protect r D₀ b α offer k δ e ε μ Q H j Ld c₀ pair z bill err)

include P in
theorem pressure_terms (fit : Fits n F) :
    DegreeTerms (S.result crop) v c₀ Λ := by
  have c0 := (T.actual_spokes t scale protect).C0
  have pos := Rat.natCast_pos.mpr J.v0
  have pn : 0≤Λ := Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.pow_nonneg c0))
    (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  have pn' : V*Λ≤(c₀:Rat) := by
    rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt pos)]
    exact P.chart_rate
  have pay := P.marker
  have b0 := Rat.mul_nonneg B.scale_nonneg offer.upper0
  have pp : 0<c₀ := Rat.natCast_pos.mp (by grind only)
  exact DegreeTerms.of_scale S crop fit J.order P.big pp P.few pn pn' P.sc

set_option maxHeartbeats 2400000 in
include P α1 rate in
theorem pressure_valid (few : g≤2*v) (Ddef : D₀=X.bound.fixedDegree) (rdef : r=X.bound.radius)
    (rad : M.radius=r) (marked : M.Z=J.book.pin.exceptional) (excess : M.ζ=C.ζ)
    (δ0 : 0≤δ) (e0 : 0≤e) (δs : δ≤C.ζ/8) (es : e≤C.ζ/8) :
    0<load ∧ (8+loadMultiple c₀)*v≤w*(load+load) ∧ topCut w K v+1≤load ∧
    0<base ∧ e≤1 ∧ δ≤1 ∧
    PinFill.base v J.a J.M≤1/4 ∧
    M.limit Q (M.guardCap D₀ old guest) (3*shadow) α ρ J.M e δ (PinFill.cost v J.a J.M)≤bill ∧
    0≤row ∧ 0≤fee ∧ threeError v chart δ e slot edge≤row ∧ rowLoss v rail chart row≤V/2 ∧
    V^2*(3*δ+(g:Rat)*(2*InteriorProbe.amplitude J.seat ρ)*e)+
      12*J.M*V*((J.a*D₀:Nat):Rat)+V^2*fee≤ρ*(V^2*(C.ε/2)) ∧
    X.totalDebit J offer M Q (M.guardCap D₀ old guest) edge α ρ ρ chart δ e row base base base w rail c₀ D₀ ≤
      V^2*fee-V*(V*base) ∧
    BulkBoard.EdgePrecision w v K A₀ (load+load) α ρ μ C.ε δ e ε
      (signedToll v rail slot edge D₀ b r chart α δ e Λ z bill err) := by
  have c0 := (T.actual_spokes t scale protect).C0
  have α0 := Rat.le_trans (by decide : (0:Rat)≤1) α1
  have p := C.joint_floor.1
  have f0 := Rat.le_trans (by decide : (0:Rat)≤1) J.m1
  have lf : 0≤linkFactor α ρ μ :=
    Rat.mul_nonneg (Rat.add_nonneg (Rat.mul_nonneg (Rat.pow_nonneg α0)
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos p)))) (by decide)) (Rat.le_of_lt (Rat.inv_pos.mpr P.positive))
  obtain ⟨t0,tb,tp⟩ := structure_tick c0 α1 p f0 C.ε0 c₀
  have lp := (thin_factor_spec t0 lf C.ε0 P.width).1
  have ex : M.Z.length≤J.a := by rw [marked]; exact J.book.pin.exceptional_bound
  obtain ⟨fence,masks,ban,blocked,rare,tiny,guards⟩ := paid_guard_parts J.v0 lp t0 P.data P.guards
  have mask : ((slot+3*edge:Nat):Rat)/V≤tick := by
    rw [←Ddef,←rdef]; exact masks
  have guard : ((M.guardCap D₀ old guest):Rat)/V≤tick := by
    rw [BulkSelection.guardCap,rad]; exact (guards _ ex).1
  obtain ⟨w0,wb⟩ := width_cheap t0 lf C.ε0 P.width P.high
  obtain ⟨rs,ls⟩ := thin_host_fees t0 lf C.ε0 P.width P.wide P.small P.high fence pair
  have inflation : M.ζ*(α^3*ρ⁻¹*J.M)≤bill/4 := by rw [excess]; exact P.inflate
  obtain ⟨p1,p2⟩ := paid_pin_toll J.v0 lp t0 P.data P.guards M rad ex α0 p f0 P.b0 P.b1
    P.toll P.δs P.es (u:=Q) P.ps inflation
  have z0 : 0≤M.ζ := excess.symm ▸ C.ζ0
  have zs := Rat.le_trans P.excess tp
  have b0 := Rat.mul_nonneg B.scale_nonneg offer.upper0
  have pay := P.marker
  have paid : B.scale*offer.upper≤(c₀:Rat) := by grind only
  have δb : δ≤base := Rat.le_trans δs (Rat.le_trans (by have := C.ζ0;grind only) zs)
  have eb : e≤base := Rat.le_trans es (Rat.le_trans (by have := C.ζ0;grind only) zs)
  obtain ⟨bt,b1,row0,fee0,fee',mid,room,all⟩ := Scaffold.paid_physical_tests J M few w0 c0 α0
    p C.ε0 rate z0 (excess.symm ▸ zs) δb eb e0 (Rat.le_trans rare tp) (q:=Q) P.bd
    (Rat.le_trans guard tp) (Rat.le_trans blocked tp) (Rat.le_trans mask tp)
    (Rat.le_trans rs tp) (Rat.le_trans wb tp) (Rat.le_trans tiny tp) paid
  refine ⟨(thin_bounds lp P.wide).1,thin_afford lp P.wide P.rich,light_charge lp P.lg P.sc,bt,
    Rat.le_trans eb b1,Rat.le_trans δb b1,p1,p2,row0,fee0,fee',mid,room,all,?_⟩
  exact precision_of_ticks J.v0 c0 α1 p P.positive C.ε0 δ0 e0 (Rat.le_of_lt P.z0)
    (Rat.le_of_lt P.b0) (Rat.le_of_lt P.err0) P.tariff P.fd P.fe P.fs P.zs P.bs P.errs
    (Rat.le_trans mask tb) (Rat.le_trans rs tb) (Rat.le_trans ban tb) ls

end BHPT.AtomPrep.Decomp.Stage
