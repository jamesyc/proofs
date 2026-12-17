module
public import BHPT.PhysicalMeasuredRetention

@[expose] public section

/-! The exact incoming target and its protected slack, paid from the same pressure receipt. -/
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
    (cost : (S.result crop).Costed w v L) (ready : S.uncut.Ready L' w v exp z C₀)
    (fit : Fits n F) (Q : Nat) (low : ∀ h∈X.hub,v≤Q*h.pins)
    (tag : Fin 5) (small : C.jointFloor≤1)

open TerminalMoments
variable (k : Nat) (u : Fin v) (d : Nat) (δ e ε μ : Rat)

local notation "Stock" => (T.colors.bulkPaint t scale protect)
local notation "Snap" => (T.nativeSnapshot t scale protect)
local notation "Chart" => (TipBook.Tape.chartRate C.jointFloor)
local notation "Board" => publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin
local notation "Sheet" => T.pressureJobs t scale protect r D₀ b α α1 rate cap thin k u
local notation "Billed" => S.pressureColumns crop X T t scale protect r D₀ α α1 rate cap offer
  cost ready fit Q low tag small
local notation "Pins" => nativePinColumns T t scale protect r D₀ b α α1 rate cap thin offer
local notation "Book" => J.book.writers J.v0 J.b0 J.b1 J.m1 J.k0 J.gap
local notation "Metric" => hubIncidence (rosterHome X.hub)


local notation "Receipt" => S.PressureReceipt crop X T t scale protect r D₀ b α α1 rate cap thin offer
  cost ready fit Q low tag small k u d δ e ε μ


variable (M : BulkSelection offer) (U : S.PressureReceipt crop X T t scale protect r D₀ b α α1 rate cap thin offer
  cost ready fit Q low tag small k u d δ e ε μ M)

/- The certificate uses the actual expanded bank denominator. -/
include U in
theorem pressure_quota_ceiling (a : HubPlacement v g) (m : a∈X.hub) :
    ((nativeHubSelectedCopies B t M.d M.k M.ω a).length:Rat) ≤ (1+2*C.ζ)*(a.pins:Rat) := by
  have q := M.upper a m
  rw [U.excess] at q
  have pos := Rat.natCast_pos.mpr (offer.active a m)
  have p := Rat.mul_le_mul_of_nonneg_left q (Rat.le_of_lt pos)
  rw [←Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt pos),Rat.one_mul,Rat.mul_comm] at p
  erw [native_hub_selected_copies_length B t M.d M.k M.ω a]
  exact p

theorem hub_load_at_site {a : HubPlacement v g} (m : a∈X.hub) :
    a.pins≤hostPinLoad X.hub a.site := by
  unfold hostPinLoad
  have q : a.pins∈X.hub.map (fun x=>if x.site=a.site then x.pins else 0) :=
    List.mem_map.mpr ⟨a,m,by simp⟩
  obtain ⟨L,R,z⟩ := List.append_of_mem q
  rw [z,List.sum_append,List.sum_cons]
  omega

/-- Pre-sampling inputs for the incoming and hub columns. Fixed
constants and actual roster geometry only; no assumption on the
realized drift or on an adaptive anchor. -/
structure IncomingScale (H j : Nat) (uPin : Rat) : Prop where
  degree : D₀=X.bound.fixedDegree
  radius : r=X.bound.radius
  old : T.old=X.skeletonEdges
  occupied : T.sk=X.occupied
  depth : T.radius=r
  mask : offer.mask=X.actualPinPool J.book.pin.exceptional r
  profile : offer.profile=J.book.pin.O
  upper : offer.upper≤J.M
  room : ∀ y,hostPinLoad X.hub y≤v
  Ebound : J.a≤admissionLimit X.bound.fixedDegree
  poly : let y := H*(v.log2.log2+1)^j
    X.bound.fixedDegree+1≤2^y ∧ X.bound.perGuest+1≤2^y ∧ X.bound.cap+1≤2^y ∧ X.bound.radius≤y
  H0 : 0<H
  z0 : 0<C.ζ
  z1 : C.ζ≤1
  δ0 : 0<δ
  δs : δ≤C.ζ/8
  e0 : 0≤e
  es : e≤C.ζ/8
  eps : 0<uPin
  bit : (Q:Rat)≤C.ζ/4*((2^t:Nat):Rat)
  fee : C.ζ*(J.M+1+J.M/(4*((1-C.ρ)*(1-C.ρ))))≤uPin
  large : IncomingPrices v H j D₀ exp J.M C.ζ uPin

variable {H j : Nat} {uPin : Rat}
  (P : S.IncomingScale crop X T t scale protect r D₀ offer (exp:=exp) Q δ e H j uPin)

include low P in
theorem pressure_bands (a : HubPlacement v g) (m : a∈X.hub) :
    Box ((a.pins:Rat)⁻¹*expectation (fun _=>1-C.ρ) (allNativePorts v g)
      (B.forecast t (rosterHubTest a))-(1+C.ζ)) (C.ζ/2) := by
  have M0 := Rat.le_trans (by decide : (0:Rat)≤1) J.m1
  have gp := P.large.guard
  have gpay := X.native_hub_guard_cutoff J.book P.Ebound H j P.H0 P.poly C.ζ M0 P.z0 gp
  have lr := Rat.natCast_le_natCast.mpr (low a m)
  rw [Rat.natCast_mul] at lr
  have line := T.all
  have mass := T.mass
  rw [P.old,P.occupied,P.depth,P.radius] at line mass
  have p0 : 0<1-C.ρ := by grind
  have p1 : 1-C.ρ≤1 := by have r := C.ρ0; grind
  exact actual_hub_surplus_from_guard_and_rounding offer.order B X.hub X.skeletonEdges X.occupied
    J.book.pin.exceptional X.bound.radius J.book.pin.O a (offer.active a m) X.hub_key_nd m line mass
    J.M M0 (J.book.pin.absolute a.site) (J.book.pin.normalized a.site) t _ C.ζ p0 p1 C.ζ0
    scale (gpay a m) (Rat.le_trans lr (Rat.mul_le_mul_of_nonneg_right P.bit Rat.natCast_nonneg))

set_option maxHeartbeats 1600000 in
include P U in
theorem pressure_incoming :
    (∀ y,0<offer.incomingTarget uPin y→
      (offer.incomingTarget uPin y:Rat)+uPin*(v:Rat)≤(M.namedStock P.mask).fixedDrift (fun _ _=>1) y) ∧
    ((PinSample.retentionScale (2*(D₀+1)) uPin*dyadicOrder v exp:Nat):Rat)≤uPin*(v:Rat)/2 := by
  obtain ⟨guard,tail,int⟩ := P.large
  refine ⟨?_,tail⟩
  intro y pos
  obtain ⟨_,rows,fd,rad,wid,os⟩ := X.source_calibration_poly J.book P.Ebound H j P.H0 P.poly
  have geo := X.pin_guard_geometry _ _ rows os
  have p0 : 0<1-C.ρ := by grind
  have p1 : 1-C.ρ≤1 := by have r := C.ρ0; grind
  have M0 := Rat.le_trans (by decide : (0:Rat)≤1) J.m1
  have bounds y x : Box (offer.profile y x) J.M := by
    rw [P.profile]
    exact J.book.pin.absolute y x
  have num := offer.incoming_fee_from_calibration (1-C.ρ) C.ζ J.M δ e uPin p0 M0
    C.ζ0 P.z1 P.δs P.e0 P.es scale P.upper P.fee
  have h0 : 0<6*H := Nat.mul_pos (by decide) P.H0
  have debit := offer.incoming_uniform_margin D₀ Q (6*H) j h0 cap tag X.skeletonEdges X.occupied
    J.book.pin.exceptional r J.M C.ζ δ e uPin M0 P.z0 (Rat.le_of_lt P.δ0) P.e0 P.eps
    P.room low P.bit guard ⟨P.degree.symm ▸ fd,P.radius.symm ▸ rad,P.degree.symm ▸ wid,
      geo.1,geo.2⟩ num int y
  have ideal := offer.incoming_ideal_from_mass J.M M0 (fun h _ x=>(bounds h.site x).2) P.room y
  have loss := (offer.incoming_mask_loss X.skeletonEdges X.occupied J.book.pin.exceptional r D₀ cap y
    P.mask J.M M0 bounds (fun h hm=>Nat.le_trans (S.hub_load_at_site X hm) (P.room h.site))).2
  let G := BulkHubOffer.incomingGuardFee X.skeletonEdges X.occupied J.book.pin.exceptional r D₀ J.M y
  have shown : offer.incomingIdeal y-G≤offer.incomingMasked y := by
    change offer.incomingIdeal y-offer.incomingMasked y≤G at loss
    grind only
  have ceiling := S.pressure_quota_ceiling crop X T t scale protect r D₀ b α α1 rate cap thin offer
    cost ready fit Q low tag small k u d δ e ε μ M U
  have drift := offer.lower_drift_from_observed D₀ cap tag y M.d M.k M.ω M.σ M.quota
    (1-C.ρ) C.ζ _ G _ rfl p0 p1 C.ζ0 scale (U.incoming y) shown ideal ceiling debit.1
  change (offer.incomingTarget uPin y:Rat)+uPin*(v:Rat)≤
    (offer.frozen M.d M.k M.ω M.quota).fixedDrift (fun _ _=>1) y
  apply Rat.le_trans _ drift
  have from_price {x y z : Rat} (h : x+y≤z) : x≤z-y := by grind only
  exact from_price (debit.2 pos)

end BHPT.AtomPrep.Decomp.Stage
