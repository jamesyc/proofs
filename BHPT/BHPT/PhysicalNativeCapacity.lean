module
public import BHPT.PhysicalSlotShare

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open BulkSnapshot

theorem quote_nonneg {v d j m l : Nat} {κ α δ e p : Rat} (v0 : 0<v)
    (k0 : 0≤κ) (a0 : 0≤α) (δ0 : 0≤δ) (e0 : 0≤e) (p0 : 0≤p) :
    0≤quoteCost v κ α δ e d j m l p := by
  unfold quoteCost frame bill fullError unitError registerError
  simp only [Rat.div_def]
  have iv := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  have x : 0≤α^3*κ := Rat.mul_nonneg (Rat.pow_nonneg a0) k0
  have h : 0≤3*δ := Rat.mul_nonneg (by decide) δ0
  have b : 0≤4*e := Rat.mul_nonneg (by decide) e0
  have p5 : 0≤κ^5 := Rat.pow_nonneg k0
  have u := Rat.add_nonneg h (Rat.mul_nonneg p5 b)
  have r := Rat.add_nonneg h (Rat.mul_nonneg (Rat.mul_nonneg p5 x) b)
  have f := Rat.add_nonneg u (Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.natCast_nonneg (a:=j+2*m)) k0) iv)
  exact Rat.add_nonneg
    (Rat.add_nonneg
      (Rat.add_nonneg (Rat.mul_nonneg f x)
        (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide)
          (Rat.mul_nonneg Rat.natCast_nonneg (Rat.pow_nonneg k0))) x) iv))
      (Rat.add_nonneg r (Rat.mul_nonneg
        (Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg k0 x)) iv)))
    (Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg p0 x))

end BHPT.AtomPrep.PinMerge.BulkBoard

/-! A *single observed history* simultaneously admits every positive
realization and pays both resource ledgers. The pin and colour
registrations precede the choice of the native path. Remaining alarms
may be registered before the choice of the same path. -/
namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition PinSample BulkSnapshot Binary Expansion
variable {v g K w l n : Nat} {F : Family g}
    (S : Stage F K w l v) (crop : S.Crops) (X : S.uncut.Scaffold v)
    {R : (S.result crop).Expansion} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    {offer : BulkHubOffer (T.colors.bulkPaint t scale protect) X.hub}

def signedToll (v d j m d₀ b r : Nat) (κ α δ e p z bill err : Rat) :=
  0+(z+6*bill)+(err+6*BulkBoard.quoteCost v κ α δ e d j m ((d₀+1)^r+(b+2*(d₀+1)^r)) p)

set_option maxHeartbeats 2000000 in
theorem native_capacity {L L' : Fin g→Nat} (cost : (S.result crop).Costed w v L)
    (M : BulkSelection offer) (δ e ε μ : Rat)
    (win : BulkWindow (publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
      (BulkGauge.state _ M.d M.k M.ω) M.σ δ e ε μ)
    (profile : offer.profile=J.book.pin.O)
    (rows : ∀ q∈nativePinColumns T t scale protect r D₀ b α α1 rate cap thin offer,
      q.Read (T.colors.bulkPaint t scale protect) M.d M.k M.ω M.σ δ e)
    {Y₀ : List (Fin v)} {exp : Nat} (mask : offer.mask=X.actualPinPool Y₀ r)
    {z C₀ bill : Rat} (ready : S.uncut.Ready L' w v (exp+5) z C₀) (bill0 : 0≤bill)
    (small : PinFill.base v J.a J.M≤1/4)
    {Q D₁ s : Nat} (low : ∀ h : X.HostHub,v≤Q*h.val.pins)
    (degree : ∀ h∈X.hub,(oldNeighbors M.old h.site).length≤D₁)
    (skel : ∀ j,(M.sk j).length≤s)
    (z0 : 0≤M.ζ)
    (price : M.limit Q (M.guardCap D₀ D₁ s) (3*((D₀+1)^r+(b+2*(D₀+1)^r)))
      α C.jointFloor J.M e δ (PinFill.cost v J.a J.M)≤bill)
    {q : List (List (M.namedStock mask).Copy)} (paid : Joint (M.namedStock mask).stock q)
    (V : BulkSeed.Tests R v) (plain : ∀ y,(fun _ _=>1)∈V y)
    (passed : (nativePinSeed T t scale protect r (BulkGauge.state _ M.d M.k M.ω) M.σ).Passed
      X (M.namedStock mask) V v z C₀ paid)
    (feeOne : C.jointFloor⁻¹*α≤C₀) (feeTwo : C.jointFloor⁻¹*α^2≤C₀) (zpos : 0≤z)
    {s₀ κ a : Rat}
    (snapshot : BulkSnapshot (T.colors.bulkPaint t scale protect) (T.actualAnchor t scale protect)
      SColorScale.ink.ordinaryEdge s₀ κ a) {k j m : Nat} {u : Fin v}
    (seen : snapshot.Heard (hubIncidence (rosterHome X.hub)) k u
      (J.book.writers J.v0 J.b0 J.b1 J.m1 J.k0 J.gap) K α δ e (BulkGauge.state _ M.d M.k M.ω) M.σ)
    (slot : ∀ i,anchorReject ((T.actualAnchor t scale protect).staticSlot i)≤j)
    (edge : ∀ x,anchorReject ((T.actualAnchor t scale protect).queryEdge x)≤m)
    {β : Rat} (fee : threeError v κ δ e j m≤β)
    (history : SkeletalHistory v g 1)
    (bills : history.map Prod.fst=S.nonhubDegreeBills)
    (chron : X.skel=(history.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse)
    (skelLedger : ∀ y,(labelMultiplicity (history.charge 0) y:Rat)≤(7/(w:Rat))*(v:Rat)+1)
    (l0 : 0<l) (K0 : w≤K)
    {pair hostCap load c₀ : Nat} (radius : X.bound.radius=r)
    (pin : ∀ y,PinSample.fibreSum (((M.namedStock mask).fixedScores (X.pinRow S.linkRates) y).map
      Prod.snd) q≤loadMultiple c₀*v)
    (afford : (8+loadMultiple c₀)*v≤w*(hostCap+load))
    (charge : topCut w K v+1≤load)
    (rk : 2*k≤r) (pair0 : 0<pair) (cap0 : 0<hostCap)
    (middle : rowLoss v (railWidth v w K l r D₀ pair hostCap load) κ β≤(v:Rat)/2)
    (β0 : 0≤β) (e0 : 0≤e) (δ0 : 0≤δ) (hcap : a≤1)
    (sc : AnchorScale w K v) (fit : Fits n F)
    (terms : DegreeTerms (S.result crop) v c₀ (2*κ^4/(v:Rat)))
    (wide : ∀ y,(V y).length+1≤v^exp)
    {err : Rat} (err0 : 0<err) (large : bulkAlarmCutoff K (exp+5) err C₀≤v)
    (initial : let O := (M.namedStock mask).allocation paid
      let start := S.freshStart crop X O pair hostCap
      ∀ y,start.cur.measuredWeight (nonhubDegrees (S.result crop)) [y]≤(8+loadMultiple c₀)*v)
    (reg : let paint := T.colors.bulkPaint t scale protect
      ∀ Z∈InteriorProbe.menu (X.scaffoldPalette.ground X.hub r) paint SColorScale.ink
        J.seat (S.sound crop) ready.fits (T.colors.ink_supply t scale protect _) C.joint_floor.1 J.v0,
        Z.Read paint M.d M.k M.ω M.σ δ e)
    (read : let G:=X.scaffoldPalette.ground X.hub r
      let modest := modest_short ready.original ready.nohub ready.fits [.direct] (by decide)
      ∀ col∈X.physicalColumns J G SColorScale.ink (T.actualAnchor t scale protect) snapshot
        (T.colors.ink_supply t scale protect G) C.joint_floor.1 cost ready.original J.same
        (Rat.le_trans (by decide : (0:Rat)≤1) α1) rate offer Q (fun h mem=>low ⟨h,mem⟩) D₀ cap modest hcap,
        col.Read (T.colors.bulkPaint t scale protect) M.d M.k M.ω M.σ δ e)
    {η τ τ₀ τ₁ τ₂ : Rat} (η0 : 0≤η) (τ0 : 0<τ) (τ2 : 0<τ₂)
    (phys : nativeSignedCutoff 4 τ (pairCharge (5*K) c₀ (C.jointFloor⁻¹*α))≤v)
    (direct : nativeSignedCutoff 4 τ₂ (BulkPulse.levy 24 48 (2*(C.jointFloor⁻¹*α*κ^3)))≤v)
    (bank : let G := X.scaffoldPalette.ground X.hub r
      let U := T.colors.bulkPaint t scale protect
      let st := BulkGauge.state U M.d M.k M.ω
      let P := T.actualAnchor t scale protect
      let A := S.freshStart crop X ((M.namedStock mask).allocation paid) pair hostCap
      ∀ f : Edge v,J.seat.pairBank G U SColorScale.ink st M.σ A ((aux P).tags st M.σ) f≤
        J.seat.oldEstimate G U SColorScale.ink st M.σ ((aux P).tags st M.σ) X (M.namedStock mask) f +
        (v:Rat)^2*(skeletonFee v w (C.jointFloor⁻¹*α)+τ₀+τ₁))
    (room : (v:Rat)^2*(3*δ+(g:Rat)*(2*InteriorProbe.amplitude J.seat C.jointFloor)*e)+
      12*J.M*(v:Rat)*((J.a*D₀:Nat):Rat) + (v:Rat)^2*η ≤ C.jointFloor*((v:Rat)^2*(C.ε/2)))
    (fits : X.totalDebit J offer M Q (M.guardCap D₀ D₁ s) m α C.jointFloor a κ δ e β τ₀ τ₁ τ₂ w
      (railWidth v w K l r D₀ pair hostCap load) c₀ D₀ ≤ (v:Rat)^2*η-(v:Rat)*((v:Rat)*τ))
    (aligned : C.ε≤C.κ)
    (calibrate : let p := 2*κ^4/(v:Rat)
      let D := railWidth v w K l r D₀ pair hostCap load
      let tol := signedToll v D j m D₀ b r κ α δ e p z bill err
      BulkBoard.EdgePrecision w v K (8+loadMultiple c₀+loadMultiple c₀) (hostCap+load)
        α C.jointFloor μ C.ε δ e ε tol) :
    let O := (M.namedStock mask).allocation paid
    let A := S.freshStart crop X O pair hostCap
    let st := BulkGauge.state (T.colors.bulkPaint t scale protect) M.d M.k M.ω
    let P := T.actualAnchor t scale protect
    let p := 2*κ^4/(v:Rat)
    ∃ run : NativeAnchorRun (S.sound crop) p A A.cur.todo,
      run.Consistent (fun Y=>Y.ShortReady X.hub r pair hostCap load) (fun Y i h row=>
        row.tags=(aux P).tags st M.σ ∧
        row.charge=anchorCharge (S.result crop) i ((S.result crop i).current (Y.cur.A i).1 h)) ∧
      ∀ other : List run.Alarm,(other.map Alarm.cost).sum<11/16→
      ∃ Y hist,∃ hit : run.Reaches Y hist,∃ far : Y.cur.GuestFar,∃ home : Y.cur.S.fixedHubs=X.hub,
      ∃ rad : r≤Y.cur.S.radius,
      let empty := S.fresh_empty crop X O pair hostCap
      let G := provisionalPressureBoard T t scale protect r run hit empty far home rad
        cost D₀ b α α1 rate cap thin st M.σ δ e ε μ win
      let U := settledProgram T t scale protect r run hit empty far home rad false
      Y.ShortReady X.hub r pair hostCap load ∧
      (∀ a∈other,a.fail Y hist=false) ∧
      (∀ i y (f : G.Field Rat),∀ ok : G.coefficients f,f∈V y→
        Box ((G.census i y f ok).update S.uncut run hist) err) ∧
      (∀ a backup,(settledMenu T t scale protect r run hit empty far home rad a backup).LocalAdmitted st M.σ) ∧
      (∀ i y,((List.finRange (S.result crop).jobs.length).map fun a =>
        (U.menu a).atSlot st M.σ i y).sum≤1) ∧
      (∀ f,((List.finRange (S.result crop).jobs.length).map fun a =>
        (U.menu a).atPhysical st M.σ f).sum≤1) := by
  intro O A st P p
  let raw := T.colors.anchorPaint t scale protect (TipBook.Tape.guestOpen X) (fun _=>true) (J.law none).first
  obtain ⟨run,rule⟩ := S.posted_branch crop X M mask paid history bills chron skelLedger
    ready.positive l0 K0 ready.few radius pin afford charge rk pair0 cap0 cap raw snapshot seen
    (J.law none).first_sum slot edge fee middle
  refine ⟨run,rule,?_⟩
  intro other budget
  have empty := S.fresh_empty crop X O pair hostCap
  obtain ⟨Y,hist,hit,far,home,rad,short,extra,pass,pred,center⟩ :=
    S.select_physical_center crop X T t scale protect r D₀ b α α1 rate cap thin run empty
      M P rule cost ready V wide err0 large feeOne feeTwo terms sc l0 snapshot k τ0 τ2 phys direct
      other budget
  obtain ⟨post,slots,others,pairs⟩ := center δ e ε μ win
  have localOK (a backup) := S.posted_admission crop X T t scale protect M mask paid run hit
    P rule far home rad rfl rfl rfl a backup
  refine ⟨Y,hist,hit,far,home,rad,short,extra,others,localOK,?_⟩
  let G := provisionalPressureBoard T t scale protect r run hit empty far home rad cost D₀ b α α1
    rate cap thin st M.σ δ e ε μ win
  have old := S.reached_old crop X T t scale protect M mask paid run hit
  have rails : ∀ i,G.Rails k pair hostCap load (railWidth v w K l r D₀ pair hostCap load) i :=
    S.nativeRails crop ready.positive l0 ready.few G cap rk pair0 cap0
  have q0 := BulkBoard.quote_nonneg (d:=railWidth v w K l r D₀ pair hostCap load) (j:=j)
    (m:=m) (l:=(D₀+1)^r+(b+2*(D₀+1)^r)) J.v0 snapshot.rate.C0
    (Rat.le_trans (by decide : (0:Rat)≤1) α1) δ0 e0 terms.lawful
  obtain ⟨slotBank,innerBank⟩ := S.physical_banked crop X T t scale protect r D₀ b α α1 rate
    cap thin run hit empty far home rad cost M δ e ε μ win profile rows mask ready bill0 small low
    degree skel z0 price paid V plain passed old feeOne feeTwo zpos snapshot seen slot edge
    fee middle q0 post rails slots pairs
  let d := railWidth v w K l r D₀ pair hostCap load
  let tol := signedToll v d j m D₀ b r κ α δ e p z bill err
  have slotRoom := settled_slot_shared T t scale protect r run hit empty far home rad cost D₀ b α
    α1 rate cap thin st M.σ δ e ε μ tol win calibrate aligned
  have simple := S.paired_price l0 ready.few ready.pos sc ready.fits
  have paired := group_price ready.original ready.fits ready.nohub ready.few ready.pos terms.large
    [.direct] (by decide)
  have modest := modest_short ready.original ready.nohub ready.fits [.direct] (by decide)
  exact settled_pressure_of_exposures T t scale protect r run hit empty far home rad cost
    D₀ b α α1 rate cap thin offer M δ e ε μ win ready.fits reg e0 η room τ η0 τ0 tol
    (settledInstalled run hit) fit ready.few O A.cur.todo_balanced terms short initial simple phys
    pass calibrate P snapshot mask profile z0 rfl δ0 ready.positive hcap Q (fun h mem=>low ⟨h,mem⟩)
    ready.original (fun _=>rfl) modest paired (fun x=>cap (.inl x)) (M.guardCap D₀ D₁ s) m
    (fun h mem=>M.guard_limit cap degree skel ⟨h,mem⟩) edge read seen slot edge β0 fee middle
    τ2 direct pred bank fits rails post (fun a=>localOK a false) slotBank (fun i y x _=>innerBank i y x)
    slotRoom

end BHPT.AtomPrep.Decomp.Stage
