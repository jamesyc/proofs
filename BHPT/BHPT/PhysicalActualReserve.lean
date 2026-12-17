module
public import BHPT.PhysicalBoughtReserve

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
local notation "Raw" => (T.actualAnchor t scale protect)
local notation "Snap" => (T.nativeSnapshot t scale protect)
local notation "Chart" => (TipBook.Tape.chartRate C.jointFloor)
local notation "gsize" => skeletonPerGuest v w K
local notation "oldWidth" => (X.columnCap*gsize)
local notation "edge" => (oldWidth+1)
local notation "g₀" => M.guardCap D₀ oldWidth gsize
local notation "linkFee" => X.edgeLink J offer M Q (a:=C.jointFloor) (δ:=δ) (e:=e) g₀ edge
local notation "V" => (v:Rat)
variable {A β τ η : Rat} {amp : Nat}
local notation "s" => primaryGain τ
local notation "χ" => primaryBits τ
local notation "h" => longMenu v Ld
local notation "dep" => (B.scale*offer.upper)
local notation "Q₀" => primaryDepth c₀
local notation "price₀" => Scaffold.predecessorToll v X.gateWidth edge Chart δ e linkFee τ
local notation "nSites" => ((X.bound.fixedDegree+1)^X.bound.radius+X.columnCap)
local notation "pHub" => (V*(2*(V/(s:Rat)))+hubBudget v C.ζ J.M (B.scale*offer.upper) δ e)
local notation "bookFee" => sourceFee v g w J.book.badGuests.length nSites J.M Chart δ e pHub price₀
local notation "p₀" => (2*Chart^4/(v:Rat))
local notation "rail" => railWidth v w K l r D₀ pair load load
local notation "slot" => (gsize+(X.bound.fixedDegree+1)^X.bound.radius)
local notation "shadow" => ((D₀+1)^r+(b+2*(D₀+1)^r))
local notation "slope" => (Scaffold.Price.pressureTick Chart α C.jointFloor J.M C.ε c₀*Scaffold.Price.rowSlope Chart)
open SmallMenu
local notation "fresh" => fun u₀:Nat=>activeFee v rail w c₀
  (stopBudget v r D₀ load X.columnCap (wideCost v h χ) u₀) Chart slope τ

local notation "collect" => captureCost v shadow χ X.columnCap
local notation "Fee" => bookFee ((fresh) collect)
local notation "Z" => PrimaryScale v w K Q D₀ r (Q₀*s+1) s Q₀ h χ Ld c₀ t Chart dep C.ζ τ
open Scaffold.Price

structure ResidualScale : Prop where
  cover : 0<A
  stock : A≤C.stock
  beta : 0<β
  thin : C.ε≤spend β (3/5+2*A⁻¹)
  small : 0<τ
  limit : τ≤paymentTick β A Chart α C.jointFloor J.M c₀
  rate : C.ζ≤τ
  matchRate : η≤τ
  incoming : uPin≤τ
  amplitude : α≤(amp:Rat)
  budget : primaryWidth τ c₀ amp≤Ld
  rich : (8+3*loadMultiple c₀)*Ld≤w
  quota : Q≤gsize
  dyad : ((48*(D₀+1)*Q:Nat):Rat)≤C.ζ*((2^t:Nat):Rat)
  cut : primaryReserveCutoff K c₀ H j Ld Chart β τ≤v
  perGuest : X.bound.perGuest≤gsize

variable (D : S.ResidualScale crop X (J:=J) (C:=C) t D₀ α Q
    (A:=A) (β:=β) (τ:=τ) (η:=η) (uPin:=uPin) (amp:=amp) (c₀:=c₀) (Ld:=Ld) (H:=H) (j:=j))

include P U I D in
set_option maxHeartbeats 1600000 in
theorem primary_reserve :
    Z ∧ Screen v shadow χ ∧ 4*shadow*Q≤blockSize v χ ∧ 4*2^χ*shadow*c₀≤v ∧
    0<s ∧ 3*s*amp*((X.bound.fixedDegree+1)^r+X.columnCap)≤v ∧
    BulkBoard.residualFee g v w J.a D₀ oldWidth load collect s α δ e η Fee uPin C≤(reserve β v:Rat) ∧
      (reserve β v:Rat)≤β*V := by
  have c0 := (T.actual_spokes t scale protect).C0
  have α0 := Rat.le_trans (by decide : (0:Rat)≤1) α1
  have p := C.joint_floor.1
  have f0 := Rat.le_trans (by decide : (0:Rat)≤1) J.m1
  have lf : 0≤linkFactor α C.jointFloor μ :=
    Rat.mul_nonneg (Rat.add_nonneg (Rat.mul_nonneg (Rat.pow_nonneg α0)
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos p)))) (by decide)) (Rat.le_of_lt (Rat.inv_pos.mpr P.positive))
  obtain ⟨t0,_,tp⟩ := structure_tick c0 α1 p f0 C.ε0 c₀
  have lp := (thin_factor_spec t0 lf C.ε0 P.width).1
  have fence := (paid_guard_parts J.v0 lp t0 P.data P.guards).1
  have host := (width_cheap t0 lf C.ε0 P.width P.high).2
  have railCost := (thin_host_fees t0 lf C.ε0 P.width P.wide P.small P.high fence pair).1
  have depth := Rat.mul_nonneg B.scale_nonneg offer.upper0
  have depthCap : dep≤(c₀:Rat) := by have p := P.marker; grind only
  have mg : g₀≤gsize+oldWidth+(D₀+1)^r+J.a+1 := by
    rw [BulkSelection.guardCap,U.radius,I.depth,U.marked]
    exact Nat.add_le_add_right (Nat.add_le_add_left J.book.pin.exceptional_bound _) _
  have gt : X.gateWidth≤gsize+X.columnCap+3 := by
    rw [Scaffold.gateWidth,Scaffold.columnCap]
    exact Nat.add_le_add_right (Nat.add_le_add D.perGuest (Nat.le_add_left ..)) _
  have bad := J.book.few_bad (fun u=>cap (.inl u))
  have sites : nSites≤(D₀+1)^r+X.columnCap := by rw [I.degree,I.radius]; exact Nat.le_refl _
  have ds : δ≤τ := by have h₁:=I.δs;have h₂:=D.rate;have h₃:=C.ζ0; grind only
  have es : e≤τ := by have h₁:=I.es;have h₂:=D.rate;have h₃:=C.ζ0; grind only
  have claim := bought_reserve J.v0 ready.few D.beta D.cover D.stock c0 α1 small f0 depth depthCap
    D.thin D.small D.limit ds es D.rate D.matchRate D.incoming D.budget P.wide D.rich D.quota D.dyad
    P.data D.cut mg gt bad sites (Rat.le_trans railCost tp) (Rat.le_trans host tp)
  simp only [Scaffold.edgeLink,U.excess,←I.degree] at claim ⊢
  exact claim

end BHPT.AtomPrep.Decomp.Stage
