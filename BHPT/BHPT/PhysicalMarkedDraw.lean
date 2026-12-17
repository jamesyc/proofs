module
public import BHPT.PhysicalTerminalCensus
public import BHPT.SolMarkedPinReady
public import BHPT.TerminalProtectedJoint

@[expose] public section

/-! Both ordered-injection and ordinary parent probes are registered before
drawing the protection tape. Their cost is charged to the same amplifier
as the pressure columns. -/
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


local notation "pins" => J.registeredMarkPinSheet offer D₀ cap tag
local notation "ordinary" => J.ordinaryWitnessSheet T.colors t scale protect
local notation "both" => (pins ++ ordinary)

variable (h G j N j₀ : Nat)
local notation "width" => (2^(G*(v.log2.log2+1)^j):Nat)
local notation "Δ" => (2*(D₀+1))

theorem witness_sheets_count {m h : Nat} (v5 : 5≤v) (h6 : 6≤h+1) (cnt : m≤v^h) :
    m+(both).length≤v^(h+1) := by
  have pow : v*v≤v^h := by rw [←Nat.pow_two];exact Nat.pow_le_pow_right (by omega) (by omega)
  have g := Nat.le_trans (J.registered_mark_pin_count offer D₀ cap tag) pow
  have i := Nat.le_trans (J.ordinary_witness_count T.colors t scale protect) pow
  have p := Nat.mul_le_mul_left (v^h) v5
  rw [List.length_append,Nat.pow_succ]
  omega

theorem witness_sheets_fit (G2 : 2≤G) (few : g≤2*v)
    (large : v≥bulkCylinderSampleCutoff (h+1) G j δ)
    (stars : 6≤width) (rad : 2*Δ≤width)
    (clock : t≤G*(v.log2.log2+1)^j) (lev : d+1≤G*(v.log2.log2+1)^j)
    (norm : 2*TipBook.markedSlotNormalizer C≤width) :
    ∀ Z∈both,VerifiedReadBudget (allNativePorts v g) (Z.outer Stock) (sampleScale v) ∧
      (∀ k,VerifiedReadBudget (planAddresses (bulkPlanSize Stock k) t)
        (Z.middle Stock d k) (sampleScale v)) ∧
      (∀ k ω,VerifiedReadBudget (colorTapeAddresses (T.colors.stock t scale protect) (allNativePorts v g))
        (Z.late Stock d k ω) (sampleScale v)) := by
  have D : D₀+1≤width := by omega
  have y := bulk_amplifier_from_cutoff G j (by omega) v
    (Nat.le_trans (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)) large)
  intro Z mem
  rcases List.mem_append.mp mem with m|m
  · apply J.registered_mark_pin_sheet_fit offer D₀ cap tag d Δ (by omega) few (Nat.le_refl _) _ Z m
    rw [Nat.mul_assoc,Nat.mul_left_comm]
    exact y (D₀+1) 5 D₀ t d (2*Δ) (by omega) stars D clock lev rad
  exact J.ordinary_witness_sheet_fit T.colors t scale protect d D₀ few offer.named cap
    (y 1 5 D₀ t d _ (by omega) stars D clock lev norm) Z m

/-- Witnesses retained on precisely the selected pressure draw. -/
structure MarkedReceipt (s : Rat) (M : BulkSelection offer) : Prop where
  base : Receipt M
  stock : ProtectedExtra C.ρ δ M.k
  slot : M.p=1-C.ρ
  edge : M.q=1-C.ρ
  reads : ∀ Z∈both,GoodRead (allNativePorts v g) (fun _=>1-C.ρ) δ M.k (Z.outer Stock) ∧
    GoodRead (planAddresses (bulkPlanSize Stock M.k) t) (planProb s) δ M.ω (Z.middle Stock M.d M.k) ∧
    GoodRead (colorTapeAddresses (T.colors.stock t scale protect) (allNativePorts v g))
      (colorTapeProb (T.colors.stock t scale protect)) δ M.σ (Z.late Stock M.d M.k M.ω)

variable (Y : List (BulkColumn v g 5)) (eps : 0<ε) (m : 0<μ)
  (slack : μ+rowError K α C.jointFloor δ e+ε≤1)
  (sizes : ∃ A h n d,bulkTestCutoff K 5 A h α C.jointFloor ε≤v ∧
      BulkSizes v A h D₀ (b+2*(D₀+1)^r) r n d)
  {h₀ : Nat} (A : S.PressureBudget crop X (J:=J) (C:=C) t r D₀ α Q k d Y h G j N j₀ h₀)
  {H j₁ : Nat} {uPin : Rat}
  (I : S.IncomingScale crop X T t scale protect r D₀ offer (exp:=exp) Q δ e H j₁ uPin)

local notation "Charged" => (Y++Billed)

set_option maxHeartbeats 2200000 in
include A I eps m slack sizes in
theorem sampled_marked_pressure (s lo : Rat)
    (G2 : 2≤G) (h6 : 6≤h+1) (keep0 : 0<C.ρ)
    (large : v≥bulkCylinderSampleCutoff (h+1) G j δ)
    (stock : terminalProtectionCutoff (h+1) δ≤v)
    (rad : 2*Δ≤width) (normal : 2*TipBook.markedSlotNormalizer C≤width)
    (t0 : 0<t) (s0 : 0≤s) (s1 : s≤1) (lo0 : 0≤lo)
    (lo1 : lo≤((1:Rat)/2)*(s-2*s^(d+1)))
    (gain : 1-e≤((2^t:Nat):Rat)*lo^t)
    (sym : ∀ x y,T.colors.ideal x y=T.colors.ideal y x)
    (N0 : 0<N) (degreeCal : 2*(D₀+1)≤N) (norm : B.scale*offer.upper≤(N:Rat))
    (hubs : X.hub.length≤v^j₀)
    (coeff : (Q:Rat)*(α^3*C.jointFloor⁻¹)≤(N:Rat)) :
    ∃ M : BulkSelection offer,
      S.MarkedReceipt crop X T t scale protect r D₀ b α α1 rate cap thin offer cost ready fit
        Q low tag small k u d δ e ε μ s M ∧ ∀ q∈Y,q.Read Stock M.d M.k M.ω M.σ δ e := by
  have mask : offer.mask=actualPinMask X.hub T.old T.sk J.book.pin.exceptional T.radius := by
    rw [I.old,I.occupied,I.depth]; exact I.mask
  have bands := S.pressure_bands crop X T t scale protect r D₀ offer Q low δ e I
  obtain ⟨count,cal,calY,farY,poly,far⟩ := S.pressure_enroll crop X T t scale protect
    r D₀ b α α1 rate cap thin offer cost ready fit Q low tag small k u d Y h G j N j₀ A
  have many := S.witness_sheets_count crop X T t scale protect D₀ cap offer tag A.v5 h6 count
  have price := S.witness_sheets_fit crop X T t scale protect D₀ cap offer tag d δ h G j
    G2 ready.few large A.stars rad A.time A.depth normal
  have hook := protected_stock_hook (h+1) h6 C.ρ δ keep0 (Rat.le_of_lt protect) I.δ0 stock ready.few
  obtain ⟨M,depth,excess,old,occ,mark,radius,extra,legal,merge,paint,obs,cols,incoming,printed,watched,a,b'⟩ :=
    sample_pin_columns_degrees_and_extra T t scale protect r D₀ b α α1 rate cap thin offer
      d Q (h+1) G j N j₀ δ e s lo G2 I.δ0 I.z0 I.z1 I.δs large mask low t0 s0 s1 lo0 lo1 I.e0 I.es gain
      sym tag ready.few (ProtectedExtra C.ρ δ) hook Sheet Charged both price many N0 degreeCal norm
      cal calY farY poly (Nat.le_trans (by decide) A.v5) A.kh A.rad hubs coeff bands far
  obtain ⟨recpt,rest⟩ := S.pressure_extract crop X T t scale protect r D₀ b α α1 rate cap thin offer
    cost ready fit Q low tag small k u d δ e ε μ Y I.δ0 I.e0 eps m slack sizes M depth excess old occ
    mark radius legal merge paint obs cols incoming printed
  refine ⟨M,⟨recpt,extra,a,b',?_⟩,rest⟩
  rw [depth]
  exact watched

end BHPT.AtomPrep.Decomp.Stage
