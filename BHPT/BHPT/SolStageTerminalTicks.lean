module
public import BHPT.SolStageTerminalPayoff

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


private theorem tickMassPos {m : Rat} (q : 1≤m) : 0<m := by grind

/-- Numerical ticks on the one realized geometry. The choices of constants
are made before sampling; none of the rows refers to a measured error. -/
structure TerminalTicks (γ : Rat) : Prop where
  γ0 : 0<γ
  radius : h+h≤r
  toll0 : 0≤tollV
  ζsmall : C.ζ≤1/2
  billRow : rowFe≤γ/96
  billToll : C.jointFloor⁻¹*tollV≤γ/32
  billPublic : surcharge/(w:Rat)≤γ/32
  billCapture : ticket*((2*collect:Nat):Rat)/(V*V)≤γ/16
  billRadius : 9*ticket*(shadow:Rat)/V≤γ/16
  clipSize : TipBook.markedClipCutoff X.bound.fixedDegree r X.columnCap (C.κ/20) (γ/4)≤v
  matchSmall : η≤γ/8
  paintConst : 3*δ≤γ/8
  paintOrd : 2*norm*e≤γ/8
  clipDir : (((X.bound.fixedDegree+1)^r+X.columnCap:Nat):Rat)*clipBill≤γ/8
  clipSlot : (shadow:Rat)*clipBill≤γ/8
  unseeded : 2*bias+2*V⁻¹≤γ/8
  dyadic : τ≤γ/8
  inflate : 4*C.ζ≤γ/8
  pairRead : (2*(Stock).bank.scale*offer.upper)*e≤γ/8
  pinRoundD : (X.hub.length:Rat)*V⁻¹*(1/((2^t:Nat):Rat))≤γ/8
  pinRoundS : ∀ i,((TipBook.Tape.slotPinHubs X i).length:Rat)*(1/((2^t:Nat):Rat))≤γ/8
  pinGuardD : ∀ y,BulkHubOffer.incomingGuardFee X.skeletonEdges X.occupied J.book.pin.exceptional r D₀ J.M y≤γ*V/8
  pinGuardS : J.M*(bias*V+1+(M.guardCap D₀ oldWidth guest:Rat))≤γ*V/8
  host : (degreeCap:Rat)≤γ*V
  old : 2*(oldWidth:Rat)≤γ*V
  guests : g≤2*v
  guestWidth : (guest:Rat)≤γ*V
  column : (X.columnCap:Rat)≤γ*V
  tailRead : 3*δ+2*e+(bias+V⁻¹)≤γ
  near : farCost≤γ*V
  unit : 1≤γ*V
  incoming : uPin≤γ
  diagonal : aStar+6*γ≤C.leaf*J.b*C.ρ/3
  largeF : let c0 := TipPlan.floor_pos a0 C.δ0 C.κ0 (tickMassPos J.m1)
      let c1 := TipPlan.floor_le_one (a:=a) (δ:=C.δ) (pad:=C.κ) J.m1
      let κ0 := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
      (Leaf.terminalSchedule aStar κStar c0 c1 κ0).cutoff≤v
  clipF : δ≤C.ρ^3/8
  lowerF : aStar≤C.ρ^3/4
  εfRoom : let c0 := TipPlan.floor_pos a0 C.δ0 C.κ0 (tickMassPos J.m1)
      let c1 := TipPlan.floor_le_one (a:=a) (δ:=C.δ) (pad:=C.κ) J.m1
      let κ0 := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
      5*γ≤(Leaf.terminalSchedule aStar κStar c0 c1 κ0).epsilon
  τfRoom : let c0 := TipPlan.floor_pos a0 C.δ0 C.κ0 (tickMassPos J.m1)
      let c1 := TipPlan.floor_le_one (a:=a) (δ:=C.δ) (pad:=C.κ) J.m1
      let κ0 := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
      γ≤(Leaf.terminalSchedule aStar κStar c0 c1 κ0).near
  edgeDamage : (2:Rat)*(oldWidth:Rat)≤C.ρ^3/8*V
  bothDamage : (oldWidth:Rat)+2*((guest+(D₀+1)^(h+h):Nat):Rat)≤C.ρ^3/8*V

def commonPayoff (γ : Rat) : PayoffRationals :=
  ⟨γ,γ,4*γ,γ,γ/4,γ/4,γ/4,5*γ,γ⟩

private theorem bill4 (γ x y z u : Rat) (hx : x≤γ/96) (hy : y≤γ/32) (hz : z≤γ/32)
    (hu : u≤γ/16) : 6*x+2*y+2*z+u≤γ/4 := by grind only

private theorem row4 (γ x y z u : Rat) (θ : 0≤γ) (hx : x≤γ/96) (hy : y≤γ/32) (hz : z≤γ/32)
    (hu : u≤γ/16) : 3*x+y+z+u≤γ/4 := by grind only

private theorem pinTick (γ xv p q d e t guard : Rat) (v0 : 0≤xv) (γ0 : 0≤γ)
    (P : p≤γ/8*xv) (Q : q≤γ/8*xv) (D : d≤γ/8) (E : e≤γ/8) (T : t≤γ/8)
    (G : guard≤γ*xv/8) : p+(q+xv*(d+e+t))+guard≤γ*xv := by
  have vg := Rat.mul_nonneg γ0 v0
  have cut := Rat.mul_le_mul_of_nonneg_left (rat_add_le (rat_add_le D E) T) v0
  simp only [Rat.div_def] at * 
  grind only

private theorem diagonalTick (γ xv a cap col u bound : Rat) (v0 : 0≤xv)
    (p : cap≤γ*xv) (c : col≤γ*xv) (s : (1:Rat)≤γ*xv) (g : u≤γ) (hb : a+6*γ≤bound) :
    a*xv+cap+col+(u*xv+u*xv+1)+γ*xv≤bound*xv := by
  have uh := Rat.mul_le_mul_of_nonneg_right g v0
  have bh := Rat.mul_le_mul_of_nonneg_right hb v0
  grind only

/-- Balanced constants discharge the complete signed terminal ledger together. -/
theorem payoff_debits_from_ticks (γ : Rat)
    (T₀ : S.TerminalTicks crop X T t scale protect r D₀ b α offer (z:=z) d δ e ε μ M
      (uPin:=uPin) (Ld:=Ld) (pair:=pair) (bill:=bill) (err:=err) (β:=β) (τ:=τ) (η:=η) a0 γ) :
    S.TerminalDebits crop X T t scale protect r D₀ b α offer (z:=z) d δ e ε μ M
      (uPin:=uPin) (Ld:=Ld) (pair:=pair) (bill:=bill) (err:=err) (β:=β) (η:=η) a0 pos
      (commonPayoff γ) := by
  let H := T₀
  have γ0 := Rat.le_of_lt H.γ0
  have v0 : 0≤V := Rat.natCast_nonneg
  have γv := Rat.mul_nonneg γ0 v0
  refine ⟨H.radius,H.toll0,H.ζsmall,?_,?_,?_,H.clipSize,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    H.largeF,H.clipF,H.lowerF,?_,γ0,H.εfRoom,H.τfRoom,H.near,H.edgeDamage,H.bothDamage,?_,?_⟩
  · simpa only [commonPayoff,Rat.mul_assoc,Rat.div_def] using bill4 _ _ _ _ _ H.billRow H.billToll H.billPublic H.billCapture
  · exact row4 _ _ _ _ _ γ0 H.billRow H.billToll H.billPublic H.billRadius
  · change 0<γ/4
    exact Rat.mul_pos H.γ0 (by decide +kernel : (0:Rat)<4⁻¹)
  · change η+(3*δ+2*norm*e+_)+γ/4≤γ
    have a := H.matchSmall; have b := H.paintConst; have c := H.paintOrd; have d := H.clipDir
    grind only
  · change η+(3*δ+2*norm*e+_+_)+γ/4≤γ
    have a := H.matchSmall; have b := H.paintConst; have c := H.paintOrd
    have d := H.clipSlot; have m := H.unseeded
    grind only
  · change η+(3*δ+norm*e)+γ/4+γ/4≤γ
    have a := H.matchSmall; have b := H.paintConst; have c := H.paintOrd
    grind only
  · intro y
    have a : (payQ).error≤γ/8*V := Rat.mul_le_mul_of_nonneg_right H.dyadic v0
    have am := Rat.natCast_le_natCast.mpr H.guests
    rw [Rat.natCast_mul] at am
    have b := Rat.mul_le_mul_of_nonneg_left am (Rat.mul_nonneg (by decide : (0:Rat)≤2) C.ζ0)
    have bb := Rat.mul_le_mul_of_nonneg_right H.inflate v0
    have bg : 2*C.ζ*(g:Rat)≤γ/8*V := Rat.le_trans (by simpa only [Rat.natCast_ofNat,←Rat.mul_assoc,(show (2:Rat)*C.ζ*2=4*C.ζ by grind only)] using b) bb
    simpa only [commonPayoff,Rat.add_assoc] using pinTick _ _ _ _ _ _ _ _ v0 γ0 a bg H.paintConst H.pairRead H.pinRoundD (H.pinGuardD y)
  · intro i
    have a : (payQ).error≤γ/8*V := Rat.mul_le_mul_of_nonneg_right H.dyadic v0
    have b := Rat.mul_le_mul_of_nonneg_right H.inflate v0
    simpa only [commonPayoff,Rat.add_assoc] using pinTick _ _ _ _ _ _ _ _ v0 γ0 a b H.paintConst H.pairRead (H.pinRoundS i) H.pinGuardS
  · change (X.columnCap:Rat)+2*γ*V≤4*γ*V
    have b := H.column
    grind only
  · change ((degreeCap+2*oldWidth:Nat):Rat)+2*γ*V≤4*γ*V
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
    have a := H.host; have b := H.old
    grind only
  · change _*V+((degreeCap+2*oldWidth+guest:Nat):Rat)≤4*γ*V
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
    have a := H.host; have b := H.old; have c := H.guestWidth
    have y := Rat.mul_le_mul_of_nonneg_right H.tailRead v0
    grind only
  · exact diagonalTick _ _ _ _ _ _ _ v0 H.near H.column H.unit H.incoming H.diagonal
  · exact Rat.mul_nonneg (by decide) γ0
  · change 4*γ*V+farCost≤5*γ*V
    have a := H.near
    grind only
  · change 4*γ≤5*γ
    grind only

end BHPT.AtomPrep.Decomp.Stage
