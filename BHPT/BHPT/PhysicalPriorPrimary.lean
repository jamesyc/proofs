module
public import BHPT.PhysicalPrimaryRegister

@[expose] public section

/-! The full pre-existing lower ledger is paid on one joint sample;
the remaining term is precisely the active signed anchor alarm. -/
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
local notation "drift" => S.primary_dual_drift crop X T t scale protect r D₀ cap offer cost ready Q low tag δ e M I Z obs
local notation "PassC" => X.widePinAlarms W J.v0 Dual drift Z.mesh
local notation "reg" => S.primaryRegister crop X T t scale protect r D₀ b α cap offer cost ready Q low tag
  k δ e ε μ M I P Z obs
local notation "nSites" => ((X.bound.fixedDegree+1)^X.bound.radius+X.columnCap)
local notation "pHub" => (V*(2*(V/(s:Rat)))+hubBudget v C.ζ J.M (B.scale*offer.upper) δ e)
local notation "bookFee" => sourceFee v g w J.book.badGuests.length nSites J.M Chart δ e pHub price₀

set_option maxHeartbeats 2000000 in
include U in
theorem prior_primary_paid (aligned : M.p=M.q)
    {q : List (List (W).Copy)} (paid : PinSample.Joint (W).stock q)
    (pass : ∀ a∈reg,a.signal q=false)
    (G : BulkBoard R v 5) (seat : G.before=J.seat)
    {fresh : Rat} (y : Fin v)
    (active : let A := S.freshStart crop X ((W).allocation paid) pair load
      V*(A.cur.measuredWeight R.primaryWeight [y]:Rat) +
        banked A T₀ y (asFare R.primaryWeight)≤V*G.primaryCount y+fresh) :
    G.sourcePlan (fun _=>1) y/V-bookFee fresh≤G.primaryCount y := by
  have old := S.spine_paid crop X T t scale protect r D₀ b α α1 rate cap thin offer
    cost ready fit Q low tag small k u d δ e ε μ M U I P.big Z.τ0 Z.gate paid
    (fun a ha=>pass a (List.mem_append_left _ ha)) obs pair load y
  obtain ⟨pin,_,primary,_⟩ := S.primary_column_reads crop X T t scale protect D₀ cap offer cost
    ready Q low tag M obs
  have h := S.primary_pin_floor crop X R cost J.same R₁ P.big One offer Q low D₀ cap tag M
    I.mask J ready.few I.profile aligned (U.excess.symm ▸ C.ζ0) (Rat.le_of_lt I.δ0) I.e0
    (by have a:=I.es; have b':=I.z1; grind)
    (by have a:=I.δs; have b':=I.z1; grind)
    Z.mark pin Z.m0 Z.s0 Z.tilt Z.room paid
    (fun a ha=>pass a (List.mem_append_right _ (List.mem_append_left _ ha))) pair load y
  have budget := S.hub_budget crop X T t scale protect r D₀ b α α1 rate cap thin offer
    cost ready fit Q low tag small k u d δ e ε μ M U I Z.bits y
  exact S.source_join crop X T t scale protect cost ready.positive ready.fits ready.few
    _ G seat I.e0 y (primary y)
    (Rat.le_trans h (Rat.add_le_add_left.mpr (Rat.add_le_add_left.mpr budget))) old active

end BHPT.AtomPrep.Decomp.Stage
