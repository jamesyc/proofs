module
public import BHPT.SolStageTerminalPinTicks
public import BHPT.SolStageTerminalFeeTicks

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



private theorem sizeMassPos {m : Rat} (q : 1≤m) : 0<m := by grind

/-- Only fixed pre/post parameter choices and large-host inequalities;
the measured signed errors are not fields of this record. -/
structure TerminalGeometry (γ : Rat) : Prop where
  γ0 : 0<γ
  γ1 : γ≤1
  radius : h+h≤r
  τsmall : τ≤γ/32
  depth : (c₀:Rat)*τ≤γ/8
  normal : 2*norm*τ≤γ/8
  εsmall : C.ε≤γ
  βsmall : β≤γ
  sparseTail : V⁻¹≤γ/32
  paintBias : bias≤γ/32
  slotBias : J.M*bias≤γ/16
  clipSize : TipBook.markedClipCutoff X.bound.fixedDegree r X.columnCap (C.κ/20) (γ/4)≤v
  clipDir : (((X.bound.fixedDegree+1)^r+X.columnCap:Nat):Rat)*clipBill≤γ/8
  clipSlot : (shadow:Rat)*clipBill≤γ/8
  billCapture : ticket*((2*collect:Nat):Rat)/(V*V)≤γ/16
  billRadius : 9*ticket*(shadow:Rat)/V≤γ/16
  guarded : bulkGuardCutoff (5*(6*H₀)^2) (2*j₁) J.M C.ζ≤v
  slotFinite : J.M*((guest+oldWidth+(D₀+1)^r+J.a+2:Nat):Rat)≤γ*V/16
  old : 2*(oldWidth:Rat)≤γ*V
  guestWidth : (guest:Rat)≤γ*V
  column : (X.columnCap:Rat)≤γ*V
  near : farCost≤γ*V
  diagonal : aStar+6*γ≤C.leaf*J.b*C.ρ/3
  largeF : let c0 := TipPlan.floor_pos a0 C.δ0 C.κ0 (sizeMassPos J.m1)
      let c1 := TipPlan.floor_le_one (a:=a) (δ:=C.δ) (pad:=C.κ) J.m1
      let κ0 := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
      (Leaf.terminalSchedule aStar κStar c0 c1 κ0).cutoff≤v
  clipF : δ≤C.ρ^3/8
  lowerF : aStar≤C.ρ^3/4
  εfRoom : let c0 := TipPlan.floor_pos a0 C.δ0 C.κ0 (sizeMassPos J.m1)
      let c1 := TipPlan.floor_le_one (a:=a) (δ:=C.δ) (pad:=C.κ) J.m1
      let κ0 := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
      5*γ≤(Leaf.terminalSchedule aStar κStar c0 c1 κ0).epsilon
  τfRoom : let c0 := TipPlan.floor_pos a0 C.δ0 C.κ0 (sizeMassPos J.m1)
      let c1 := TipPlan.floor_le_one (a:=a) (δ:=C.δ) (pad:=C.κ) J.m1
      let κ0 := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
      γ≤(Leaf.terminalSchedule aStar κStar c0 c1 κ0).near
  edgeDamage : (2:Rat)*(oldWidth:Rat)≤C.ρ^3/8*V
  bothDamage : (oldWidth:Rat)+2*((guest+(D₀+1)^(h+h):Nat):Rat)≤C.ρ^3/8*V

set_option maxHeartbeats 950000 in
include U I in
theorem terminal_ticks_from_geometry {Ac : Rat}
    (P : S.PressureScale crop X T t scale protect r D₀ b α offer k δ e ε μ Q H j Ld c₀ pair z bill err)
    (D : S.ResidualScale crop X (J:=J) (C:=C) t D₀ α Q
      (A:=Ac) (β:=β) (τ:=τ) (η:=η) (uPin:=uPin) (amp:=amp) (c₀:=c₀) (Ld:=Ld) (H:=H) (j:=j))
    (Q0 : 0<Q) (hosts : (degreeCap:Rat)≤β*V)
    (γ : Rat)
    (G : S.TerminalGeometry crop X (J:=J) (C:=C) t r D₀ b α d δ
      (H₀:=H₀) (j₁:=j₁) (c₀:=c₀) (β:=β) (τ:=τ) a0 γ) :
    S.TerminalTicks crop X T t scale protect r D₀ b α offer (z:=z) d δ e ε μ M
      (uPin:=uPin) (Ld:=Ld) (pair:=pair) (bill:=bill) (err:=err) (β:=β) (τ:=τ) (η:=η) a0 γ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,E⟩ :=
    S.pressure_valid crop X T t scale protect r D₀ b α α1 rate offer k δ e ε μ Q H j Ld c₀ pair z bill err M P
      ready.few I.degree I.radius (U.radius.trans I.depth) U.marked U.excess
      (Rat.le_of_lt I.δ0) I.e0 I.δs I.es
  obtain ⟨role,toll,sur⟩ := BulkBoard.terminal_bill_precision E α1 C.joint_floor.1 P.positive G.εsmall
  obtain ⟨roundD,roundS⟩ := S.terminal_dyadic_ticks crop X (J:=J) (C:=C) t D₀ cap Q ready.few Q0 D.dyad
  have ζ := D.rate
  have τ' := G.τsmall
  have γ1 := G.γ1
  have ζhalf : C.ζ≤1/2 := by grind only
  have τ8 : τ≤γ/8 := by have γ0 := Rat.le_of_lt G.γ0;grind only
  have δτ : δ≤τ := by have a := I.δs;have b := C.ζ0;grind only
  have eτ : e≤τ := by have a := I.es;have b := C.ζ0;grind only
  have ητ := D.matchRate
  have dep : 2*(Stock).bank.scale*offer.upper≤(c₀:Rat) := by
    have q := P.marker
    change 2*B.scale*offer.upper≤_
    grind only
  have dep0 : 0≤(c₀:Rat) := Rat.natCast_nonneg
  have de := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right dep I.e0)
    (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left eτ dep0) G.depth)
  have posV := Rat.natCast_nonneg (a:=v)
  have pinGuard (y : Fin v) : BulkHubOffer.incomingGuardFee X.skeletonEdges X.occupied
      J.book.pin.exceptional r D₀ J.M y≤γ*V/8 := by
    have old := S.terminal_direction_guard crop X T t scale protect r D₀ offer Q δ e I G.guarded y
    have b : C.ζ/4≤γ/8 := by have g0 := Rat.le_of_lt G.γ0;grind only
    have c := Rat.mul_le_mul_of_nonneg_right b posV
    exact Rat.le_trans old (by simpa only [Rat.div_def,Rat.mul_assoc,Rat.mul_comm (8:Rat)⁻¹] using c)
  have slotGuard := S.terminal_slot_guard crop X T t scale protect r D₀ b α α1 rate cap thin offer
      cost ready fit Q low tag small k u d δ e ε μ M U I γ G.slotBias G.slotFinite
  have unit : 1≤γ*V := by
    have hV := Rat.mul_le_mul_of_nonneg_right G.sparseTail posV
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr J.v0))] at hV
    have z := Rat.mul_nonneg (Rat.le_of_lt G.γ0) posV
    dsimp only [Rat.div_def] at hV
    grind only
  refine ⟨G.γ0,G.radius,E.sign,ζhalf,role,toll,sur,G.billCapture,G.billRadius,G.clipSize,
    Rat.le_trans ητ τ8,?_,?_,G.clipDir,G.clipSlot,?_,τ8,?_,de,?_,?_,pinGuard,slotGuard,
    Rat.le_trans hosts (Rat.mul_le_mul_of_nonneg_right G.βsmall posV),G.old,ready.few,
    G.guestWidth,G.column,?_,G.near,unit,?_,G.diagonal,G.largeF,G.clipF,G.lowerF,G.εfRoom,G.τfRoom,
    G.edgeDamage,G.bothDamage⟩
  · grind only
  · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left eτ
      (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)) G.normal
  · have p := G.paintBias;have q := G.sparseTail
    grind only
  · grind only
  · exact Rat.le_trans roundD (Rat.le_trans ζ τ8)
  · intro i
    exact Rat.le_trans (roundS i) (Rat.le_trans ζ τ8)
  · refine Rat.le_trans (rat_add_le
      (rat_add_le (Rat.mul_le_mul_of_nonneg_left δτ (by decide : (0:Rat)≤3))
        (Rat.mul_le_mul_of_nonneg_left eτ (by decide : (0:Rat)≤2)))
      (rat_add_le G.paintBias G.sparseTail)) ?_
    have gp := Rat.le_of_lt G.γ0
    grind only
  · have p := D.incoming;have r := G.γ0
    grind only

end BHPT.AtomPrep.Decomp.Stage
