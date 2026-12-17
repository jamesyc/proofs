module
public import BHPT.PhysicalPaidSpine

@[expose] public section

/-! Three families of extra injection readings for the whole primary
lower pressure. All prices are registered before the permutation draw. -/
namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion

open SmallMenu
structure PrimaryScale (v w K Q D₀ r m s Q₀ h χ Ld c₀ t : Nat) (chart depth ζ τ : Rat) : Prop where
  early : 6≤v
  mark : 3+96*depth≤(Q₀:Rat)
  tilt : Q₀*s≤m
  s0 : 0<s
  m0 : 0<m
  room : (5*K+1)*(14*m+2)*s≤v.log2^2
  bits : ((48*(D₀+1)*Q:Nat):Rat)≤ζ*((2^t:Nat):Rat)
  scr : Screen v h χ
  mesh : 4*h*Q₀≤blockSize v χ
  mask : 4*2^χ*h*c₀≤v
  rich : (8+3*loadMultiple c₀)*Ld≤w
  width : (D₀+1)^r+(thinLoad v Ld + thinLoad v Ld)+(thinLoad v Ld + thinLoad v Ld)≤h
  τ0 : 0<τ
  gate : priceLimit 4 24 48 τ (chart^3)≤v
  host : nativeSignedCutoff 4 τ (pairCharge (5*K) c₀ 1)≤v
  direct : nativeSignedCutoff 4 τ (BulkPulse.levy 24 48 (1*chart^3))≤v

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
local notation "Modest" => (modest_short ready.original ready.nohub ready.fits [Hop.direct] (by decide))
local notation "One" => X.primary_modest R ready.original cost J.same J.v0 ready.fits
local notation "Dual" => modest_short ready.original X.valid.no_hub ready.fits [Hop.both] (by decide)
local notation "PinRows" => X.wideColumns One offer Q low D₀ cap tag
local notation "DualRows" => X.wideColumns Dual offer Q low D₀ cap tag
local notation "Spine" => fun y=>X.spineColumn Raw y Snap ready.original J.same R cost Modest
local notation "Plant" => fun y=>R.primarySlotColumn Raw y Snap cost (S.sound crop) ready.fits
local notation "All" => S.primaryColumns crop X T t scale protect D₀ cap offer cost ready Q low tag

local notation "Palette" => (X.scaffoldPalette.ground X.hub r)
local notation "Supply" => (T.colors.ink_supply t scale protect Palette)
local notation "Val" => (Rat.le_trans (by decide : (0:Rat)≤1) α1)
local notation "gsize" => skeletonPerGuest v w K
local notation "oldWidth" => (X.columnCap*gsize)
local notation "edge" => (oldWidth+1)
local notation "g₀" => M.guardCap D₀ oldWidth gsize
local notation "linkFee" => X.edgeLink J offer M Q (a:=C.jointFloor) (δ:=δ) (e:=e) g₀ edge
local notation "V" => (v:Rat)
local notation "st" => BulkGauge.state Stock M.d M.k M.ω
local notation "T₀" => NativeAnchorPaint.tags (aux Raw) st M.σ
local notation "W" => M.namedStock I.mask

variable {m s Q₀ h χ : Nat} {τ : Rat}
   (Z : PrimaryScale v w K Q D₀ r m s Q₀ h χ Ld c₀ t (TipBook.Tape.chartRate C.jointFloor) (B.scale*offer.upper) C.ζ τ)
   (obs : ∀ u∈S.primaryColumns crop X T t scale protect D₀ cap offer cost ready Q low tag,
     u.Read (T.colors.bulkPaint t scale protect) M.d M.k M.ω M.σ δ e)

local notation "R₀" => group_price ready.original ready.fits ready.nohub ready.few J.v0 P.big [Hop.direct] (by decide)
local notation "R₁" => S.paired_price P.small ready.few J.v0 P.sc ready.fits
local notation "PassA" => X.plainGateAlarms ready.original J.same (BulkSnapshot.bounded Snap st M.σ) R cost W R₀ Z.τ0 Z.gate
local notation "PassB" => S.primaryPinAlarms crop X R cost J.same R₁ P.big W Z.m0
local notation "price₀" => Scaffold.predecessorToll v X.gateWidth edge Chart δ e linkFee τ

private theorem le_one_eighth {x y : Rat} (h : y≤1) (g : x≤y/8) : x≤1 := by grind

include obs Z in
theorem primary_dual_drift (y : Fin v) :
    (W).fixedDrift (X.pinRow (S.uncut.tariff [Hop.both])) y≤(Q₀:Rat)*(v:Rat) := by
  have rr := (S.primary_column_reads crop X T t scale protect D₀ cap offer cost ready
    Q low tag M obs).2.1
  exact X.wide_drift Dual offer Q low D₀ cap tag M I.mask ready.few I.e0
    (by have a:=I.es; have b:=I.z1; apply le_one_eighth b a)
    (by have a:=I.δs; have b:=I.z1; apply le_one_eighth b a) Z.mark rr y

local notation "drift" => S.primary_dual_drift crop X T t scale protect r D₀ cap offer cost ready Q low tag δ e M I Z obs
local notation "PassC" => X.widePinAlarms W J.v0 Dual drift Z.mesh

noncomputable def primaryRegister : List (PinSample.Alarm (W).stock) :=
    PassA ++ (PassB ++ PassC)

theorem primary_register_price :
    ((S.primaryRegister crop X T t scale protect r D₀ b α cap offer cost ready Q low tag
      k δ e ε μ M I P Z obs).map PinSample.Alarm.cost).sum < 1/32 := by
  have a := X.plain_gate_cost ready.original J.same ((Snap).bounded st M.σ) R cost W R₀
    Z.τ0 Z.gate P.big (Nat.le_trans (by decide : 4≤6) Z.early)
  have b₁ := S.primary_pin_few crop X R cost J.same R₁ P.big W Z.early Z.m0
  have p := X.wide_pin_cost W J.v0 Dual drift Z.mesh Z.scr
  simp only [primaryRegister,List.map_append,List.sum_append]
  grind only

end BHPT.AtomPrep.Decomp.Stage
