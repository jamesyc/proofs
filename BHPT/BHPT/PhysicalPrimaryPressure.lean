module
public import BHPT.PhysicalPriorPrimary

@[expose] public section

/-! Full primary lower estimate (E) on the actual pressure board.
All adaptive terms are measured jointly with the slot and edge
upper bounds, and no second paint, permutation or anchor is used. -/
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
local notation "p₀" => (2*Chart^4/(v:Rat))
local notation "rail" => railWidth v w K l r D₀ pair load load
local notation "slot" => (gsize+(X.bound.fixedDegree+1)^X.bound.radius)
local notation "shadow" => ((D₀+1)^r+(b+2*(D₀+1)^r))
local notation "slope" => (Scaffold.Price.pressureTick Chart α C.jointFloor J.M C.ε c₀*Scaffold.Price.rowSlope Chart)
local notation "terms" => S.pressure_terms crop X T t scale protect r D₀ b α offer k δ e ε μ Q H j Ld c₀ pair z bill err P fit

open SmallMenu
local notation "fresh" => fun u₀:Nat=>activeFee v rail w c₀
  (stopBudget v r D₀ load X.columnCap (wideCost v h χ) u₀) Chart slope τ

set_option maxHeartbeats 4000000 in
include U in
theorem primary_pressure (aligned : M.p=M.q)
    (history : SkeletalHistory v g 1)
    (bills : history.map Prod.fst=S.nonhubDegreeBills)
    (chron : X.skel=(history.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse)
    (skelLedger : ∀ y,(labelMultiplicity (history.charge 0) y:Rat)≤(7/(w:Rat))*(v:Rat)+1)
    (helmet : ∀ y,X.oldPaid (S.uncut.tariff [Hop.both]) [y]≤2329*v)
    {q : List (List (W).Copy)} (paid : PinSample.Joint (W).stock q)
    (pass : ∀ a∈reg,a.signal q=false)
    (links : ∀ y,PinSample.fibreSum (((W).fixedScores (X.pinRow S.linkRates) y).map Prod.snd) q≤
      loadMultiple c₀*v)
    (run : NativeAnchorRun (S.sound crop) p₀
      (S.freshStart crop X ((W).allocation paid) pair load)
      (S.freshStart crop X ((W).allocation paid) pair load).cur.todo)
    (rule : run.Consistent (fun Y=>Y.ShortReady X.hub r pair load load) (fun Y i h row=>
        row.tags=T₀ ∧
        row.charge=anchorCharge (S.result crop) i ((S.result crop i).current (Y.cur.A i).1 h)))
    {Y : NativeAnchorState (S.result crop) v (X.oldSlots ((W).allocation paid)) (X.oldEdges ((W).allocation paid))}
    {hist : Trace v} (hit : run.Reaches Y hist) (far : Y.cur.GuestFar) (home : Y.cur.S.fixedHubs=X.hub)
    (rad : r≤Y.cur.S.radius)
    (short : Y.ShortReady X.hub r pair load load)
    (safe : ∀ a∈S.negativeMenu crop X R cost ready J.same P.small P.sc P.cheap terms
      k T₀ (BulkSnapshot.bounded Snap st M.σ) run
      (S.freshStart crop X ((W).allocation paid) pair load).cur.todo_balanced Z.mask Z.τ0 Z.host Z.direct,
      a.fail Y hist=false)
    (u₀ : Nat) :
    let empty := S.fresh_empty crop X ((W).allocation paid) pair load
    let G := provisionalPressureBoard T t scale protect r run hit empty far home rad
      cost D₀ b α α1 rate cap thin st M.σ δ e ε μ U.window
    S.uncut.SmallCapture G.radius u₀ G.label →
    ∀ y,G.sourcePlan (fun _=>1) y/V-bookFee ((fresh) u₀)≤G.primaryCount y := by
  intro empty G capture y
  obtain ⟨_,_,_,_,_,_,_,_,row0,_,fee,mid,_,_,_⟩ :=
    S.pressure_valid crop X T t scale protect r D₀ b α α1 rate offer k δ e ε μ Q H j Ld c₀ pair z
      bill err M P ready.few I.degree I.radius (U.radius.trans I.depth) U.marked U.excess
      (Rat.le_of_lt I.δ0) I.e0 I.δs I.es
  have rejection (i) : anchorReject ((Raw).staticSlot i)≤slot := by
    apply Nat.le_trans (T.actual_anchor_slot_loss t scale protect i)
    apply Nat.add_le_add_right
    rw [Scaffold.occupied,List.length_map]
    exact S.uncut_skeleton_small i
  have ban (z : Fin v) : anchorReject ((Raw).queryEdge z)≤edge :=
    S.uncut_static_edge_loss X (T.colors.anchorPaint t scale protect (fun _ _=>true)
      (fun _=>true) (J.law none).first) (fun _=>rfl) z
  have full := U.heard.three_rows G (r':=k) (Nat.le_refl _) rfl rfl rfl
    (J.law none).first_sum rejection ban fee
  have active := S.paid_new_primary crop X R cost ready J.same P.small P.sc P.cheap terms
    W drift Z.mesh helmet paid (fun a ha=>pass a (List.mem_append_right _ (List.mem_append_right _ ha)))
    Z.mask Z.τ0 Z.host Z.direct run hit G Raw ((Snap).bounded st M.σ) safe
    history bills chron skelLedger links P.later (Nat.lt_of_lt_of_le (Nat.succ_pos _) P.width) Z.rich short P.quota cap Z.width
    (b:=b+2*(D₀+1)^r) capture rfl rfl rfl rule P.rank full mid row0 y
  have seat : G.before=J.seat := native_before_interior T t scale protect r run hit empty far
    home rad cost D₀ b α α1 rate cap thin M.d M.k M.ω M.σ δ e ε μ U.window
  exact S.prior_primary_paid crop X T t scale protect r D₀ b α α1 rate cap thin offer
    cost ready fit Q low tag small k u d δ e ε μ M U I P Z obs aligned paid pass G seat y active

end BHPT.AtomPrep.Decomp.Stage
