module
public import BHPT.PhysicalPrimaryColumns

@[expose] public section

/-! The signed old-predecessor term consumes the direct masks and
gate transfers already enrolled for physical pressure, plus the
two spine signs and the lower injection alarm. -/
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


variable (big : 16≤v.log2) {τ : Rat} (τ0 : 0<τ)
    (gate : priceLimit 4 24 48 τ ((TipBook.Tape.chartRate C.jointFloor)^3)≤v)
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
local notation "R₀" => group_price ready.original ready.fits ready.nohub ready.few J.v0 big [Hop.direct] (by decide)
local notation "pass₀" => X.plainGateAlarms ready.original J.same (BulkSnapshot.bounded Snap st M.σ) R cost W R₀ τ0 gate
local notation "price₀" => Scaffold.predecessorToll v X.gateWidth edge Chart δ e linkFee τ

set_option maxHeartbeats 1800000 in
include U in
theorem spine_paid {q : List (List (W).Copy)} (paid : PinSample.Joint (W).stock q)
    (pass : ∀ a∈pass₀,a.signal q=false)
    (obs : ∀ u∈All,u.Read Stock M.d M.k M.ω M.σ δ e)
    (pair load : Nat) (y : Fin v) :
    let A := S.freshStart crop X ((W).allocation paid) pair load;
    -(V^2*price₀)≤oldDirect A T₀ y (asFare R.primaryWeight) := by
  intro A
  obtain ⟨_,_,_,read⟩ := S.pressure_column_reads crop X T t scale protect
    r D₀ α α1 rate cap offer cost ready fit Q low tag small M U.columns
  have spine := (S.primary_column_reads crop X T t scale protect D₀ cap offer cost ready
    Q low tag M obs).2.2.2 y
  have degree (h : HubPlacement v g) (_ : h∈X.hub) : (oldNeighbors M.old h.site).length≤oldWidth := by
    rw [U.skeleton,I.old]
    exact X.physical_skeleton_degree _ S.uncut_skeleton_small h.site
  have skel (i) : (M.sk i).length≤gsize := by
    rw [U.occupation,I.occupied,Scaffold.occupied,List.length_map]
    exact S.uncut_skeleton_small i
  have ban (z : Fin v) : anchorReject ((Raw).queryEdge z)≤edge :=
    S.uncut_static_edge_loss X (T.colors.anchorPaint t scale protect (fun _ _=>true)
      (fun _=>true) (J.law none).first) (fun _=>rfl) z
  have link := X.link_receipts J Palette SColorScale.ink Raw Snap Supply C.joint_floor.1 cost
    ready.original J.same Val rate offer M Q low D₀ cap Modest small read
  have non := X.edge_link_nonneg J Raw Snap offer M Q (U.excess.symm ▸ C.ζ0) I.e0
    (Rat.le_of_lt I.δ0) g₀ edge
  have abs (h : X.HostHub) (z : Fin v) : Box (offer.profile h.val.site z) J.M := by
    rw [I.profile]; exact J.book.pin.absolute _ _
  have norm (h : X.HostHub) : anchorSum (offer.profile h.val.site)=V := by
    rw [I.profile]; exact J.book.pin.normalized _
  exact X.old_direct_floor Raw y Snap ready.original J.same R cost Modest small M I.mask
    (Rat.le_trans (by decide : (0:Rat)≤1) J.m1) abs norm non
    (fun z h hz=>⟨link z h hz,X.direct_link_fee J Raw Snap offer M Q low small g₀ edge
      (fun h hm=>M.guard_limit cap degree skel ⟨h,hm⟩) ban z h⟩) R₀ τ0 gate paid A
    (S.fresh_empty crop X _ pair load) (fun _=>rfl) (S.fresh_preserves crop X _ pair load)
    pass I.e0 spine (ban y)

end BHPT.AtomPrep.Decomp.Stage
