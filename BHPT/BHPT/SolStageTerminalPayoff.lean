module
public import BHPT.PhysicalTerminalPayoff
public import BHPT.SolStageTerminalFinalize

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


private theorem termMassPos {m : Rat} (q : 1≤m) : 0<m := by grind

structure PayoffRationals where
  d₀ : Rat
  s₀ : Rat
  E₀ : Rat
  E₁ : Rat
  τ₁ : Rat
  tollD : Rat
  tollS : Rat
  εf : Rat
  τf : Rat

/-- Scalar-only obligations for the final Stage; paint and matching receipts
are supplied by ReadyToMatch, not hypothesized here. -/
structure TerminalDebits (N : PayoffRationals) : Prop where
  radius : h+h≤r
  toll0 : 0≤tollV
  ζsmall : C.ζ≤1/2
  invoiceD : 6*rowFe+2*C.jointFloor⁻¹*tollV+2*surcharge/(w:Rat)+ticket*((2*collect:Nat):Rat)/(((hostOrder n):Rat)*((hostOrder n):Rat))≤N.tollD
  invoiceS : 3*rowFe+C.jointFloor⁻¹*tollV+surcharge/(w:Rat)+9*ticket*(shadow:Rat)/((hostOrder n):Rat)≤N.tollS
  clip0 : 0<N.τ₁
  clipSize : TipBook.markedClipCutoff X.bound.fixedDegree r X.columnCap (C.κ/20) N.τ₁≤(hostOrder n)
  ordDroom : η+(3*δ+2*norm*e+(((X.bound.fixedDegree+1)^r+X.columnCap:Nat):Rat)*clipBill)+N.tollD≤N.d₀
  ordSroom : η+(3*δ+2*norm*e+(2*bias+2*((hostOrder n):Rat)⁻¹)+(shadow:Rat)*clipBill)+N.tollS≤N.s₀
  ordJroom : η+(3*δ+norm*e)+N.τ₁+N.tollD≤N.E₁
  pinDroom : ∀ y,(payQ).error+ (2*C.ζ*(g:Rat)+((hostOrder n):Rat)*(3*δ+(2*(Stock).bank.scale*offer.upper)*e+
          (X.hub.length:Rat)*((hostOrder n):Rat)⁻¹*(1/((2^t:Nat):Rat)))+
          BulkHubOffer.incomingGuardFee X.skeletonEdges X.occupied J.book.pin.exceptional r D₀ J.M y)≤N.d₀*((hostOrder n):Rat)
  pinSroom : ∀ i,(payQ).error+(4*C.ζ*((hostOrder n):Rat)+((hostOrder n):Rat)*(3*δ+(2*(Stock).bank.scale*offer.upper)*e+
          ((TipBook.Tape.slotPinHubs X i).length:Rat)*(1/((2^t:Nat):Rat)))+
          J.M*(bias*((hostOrder n):Rat)+1+(M.guardCap D₀ oldWidth guest:Rat)))≤N.s₀*((hostOrder n):Rat)
  sumD : (X.columnCap:Rat)+2*N.d₀*((hostOrder n):Rat)≤N.E₀*((hostOrder n):Rat)
  sumS : ((degreeCap+2*oldWidth:Nat):Rat)+2*N.s₀*((hostOrder n):Rat)≤N.E₀*((hostOrder n):Rat)
  sumT : ((3*δ+2*e+(bias+((hostOrder n):Rat)⁻¹))*((hostOrder n):Rat)+((degreeCap+2*oldWidth+guest:Nat):Rat))≤N.E₀*((hostOrder n):Rat)
  sumJ : aStar*((hostOrder n):Rat)+farCost+(X.columnCap:Rat)+(uPin*((hostOrder n):Rat)+uPin*((hostOrder n):Rat)+1)+N.E₁*((hostOrder n):Rat)≤
      C.leaf*J.b*C.ρ/3*((hostOrder n):Rat)
  largeF : let c0 := TipPlan.floor_pos a0 C.δ0 C.κ0 (termMassPos J.m1)
      let c1 := TipPlan.floor_le_one (a:=a) (δ:=C.δ) (pad:=C.κ) J.m1
      let κ0 := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
      (Leaf.terminalSchedule aStar κStar c0 c1 κ0).cutoff≤(hostOrder n)
  clipF : δ≤C.ρ^3/8
  lowerF : aStar≤C.ρ^3/4
  εf0 : 0≤N.εf
  τf0 : 0≤N.τf
  εfRoom : let c0 := TipPlan.floor_pos a0 C.δ0 C.κ0 (termMassPos J.m1)
      let c1 := TipPlan.floor_le_one (a:=a) (δ:=C.δ) (pad:=C.κ) J.m1
      let κ0 := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
      N.εf≤(Leaf.terminalSchedule aStar κStar c0 c1 κ0).epsilon
  τfRoom : let c0 := TipPlan.floor_pos a0 C.δ0 C.κ0 (termMassPos J.m1)
      let c1 := TipPlan.floor_le_one (a:=a) (δ:=C.δ) (pad:=C.κ) J.m1
      let κ0 := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
      N.τf≤(Leaf.terminalSchedule aStar κStar c0 c1 κ0).near
  dirty : farCost≤N.τf*((hostOrder n):Rat)
  edgeDamage : (2:Rat)*(oldWidth:Rat)≤C.ρ^3/8*((hostOrder n):Rat)
  bothDamage : (oldWidth:Rat)+2*((guest+(D₀+1)^(h+h):Nat):Rat)≤C.ρ^3/8*((hostOrder n):Rat)
  final : N.E₀*((hostOrder n):Rat)+farCost≤N.εf*((hostOrder n):Rat)
  finalLe : N.E₀≤N.εf

set_option maxHeartbeats 1600000 in
/-- Enter the paid terminal round from the single genuine Stage payoff.
Only explicit scalar debits and the matching cutoff remain caller inputs. -/
theorem pack_from_terminal_payoff
    (P : S.PressureScale crop X T t scale protect r D₀ b α offer k δ e ε μ Q H j Ld c₀ pair z bill err)
    (a1 : a≤C.leaf)
    (payoff : S.ReadyToMatch crop X T t scale protect r D₀ b α α1 rate cap thin offer
      cost ready fit Q low tag small k u d δ e ε μ M U I (Ld:=Ld) (pair:=pair)
      (err:=err) (bill:=bill) (β:=β) (η:=η) (amp:=amp) a0 a1 pos)
    {s : Rat} (MR : S.MarkedReceipt crop X T t scale protect r D₀ b α α1 rate cap thin offer
      cost ready fit Q low tag small k u d δ e ε μ s M)
    (lo : Rat) (s0 : 0≤s) (s1 : s≤1) (lo0 : 0≤lo)
    (lo1 : lo≤((1:Rat)/2)*(s-2*s^(d+1))) (gains : 1-e≤((2^t:Nat):Rat)*lo^t)
    (G₀ j₂ n' ℓ : Nat) (μ' : Rat) (meterSize : (K+1:Nat)≤μ') (η0 : 0<η)
    (large : bulkPaidCutoff K 5 4 G₀ j₂ α C.jointFloor ε μ μ' η≤v)
    (sizes : BulkSizes v G₀ j₂ D₀ (b+2*(D₀+1)^r) r n' ℓ)
    (v4 : 4≤v) (sparse : pair*(v).log2^3≤v) (nonhub : (S.result crop).NonhubCap pair)
    (sat : totalEdges F=hostBudget n)
    (N : PayoffRationals)
    (debit : S.TerminalDebits crop X T t scale protect r D₀ b α offer (z:=z) d δ e ε μ M
      (uPin:=uPin) (Ld:=Ld) (pair:=pair) (bill:=bill) (err:=err) (β:=β) (η:=η) a0 pos N) :
    Nonempty (Packing n F) := by
  obtain ⟨fee,prim,enough⟩ := payoff.prim
  let st := BulkGauge.state Stock M.d M.k M.ω
  let raw := rawTerminalSlots Stock st M.σ 1
  let geo := rawTerminalGraph Stock st M.σ 1
  let tests := S.installedTests crop X T a0 a1 M.k raw geo
  let alarms := T.weightedPinAlarms a0 a1 raw (M.namedStock I.mask) geo payQ payQ
    payoff.jump payoff.jump payoff.burnD payoff.burnS
  exact S.terminal_from_primary crop X T t scale protect r D₀ b α α1 rate cap thin offer
    cost ready fit Q low tag small k u d δ e ε μ M U I P tests (primaryBits τ)
    a0 a1 degreeCap amp (primaryGain τ) payoff.gain payoff.bound payoff.size
    G₀ j₂ h n' ℓ μ' η meterSize η0 large sizes v4 sparse nonhub sat fee payoff.testJ
    MR lo s0 s1 lo0 lo1 gains payQ payQ payoff.jump payoff.jump payoff.burnD payoff.burnS
    debit.radius enough alarms prim (fun _ a=>a) payoff.testI payoff.ink payoff.direction payoff.slot payoff.tail
    debit.toll0 debit.ζsmall N.d₀ N.s₀ N.E₀ N.E₁ N.τ₁ N.tollD N.tollS
    debit.invoiceD debit.invoiceS debit.clip0 debit.clipSize debit.ordDroom debit.ordSroom debit.ordJroom
    debit.pinDroom debit.pinSroom debit.sumD debit.sumS debit.sumT debit.sumJ
    N.εf N.τf debit.largeF debit.clipF debit.lowerF debit.εf0 debit.τf0 debit.εfRoom debit.τfRoom
    debit.dirty debit.edgeDamage debit.bothDamage debit.final debit.finalLe

end BHPT.AtomPrep.Decomp.Stage
