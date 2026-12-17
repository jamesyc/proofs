module
public import BHPT.TerminalNativePinScore
public import BHPT.AtomDecompAJactual
public import BHPT.AtomDecompAGjoin
public import BHPT.TerminalPrintedEnroll

@[expose] public section

/-! # Native pre-injection colour columns

When two reads share the running host, their swapped comparison is impossible
already at a single locality radius: the genuine source column removes running
hosts in the target's own ball. There is no need to widen the old pin mask.
-/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary PinColor BulkPattern
variable {v g c : Nat} {P : BulkPaint v g c}

namespace BulkLink

theorem probe_unbanned (L : BulkLink P) (first : Bool) (u : Fin v) {a : BulkWire v g c}
    (m : a∈BulkGauge.wires (L.layer first u)) : u∉L.ban := by
  unfold layer at m
  split at m <;> simp_all [BulkGauge.wires]

/-- The direct coordinate matching is excluded by the fixed targets,
and the swapped matching by an independently enforced running-host ban. -/
theorem cleared_separated (L : BulkLink P) (first : Bool) (f : Fin v→Rat) (C : Rat)
    (c0 : 0≤C) (bound : ∀ u,Box (f u) C) (h : HubPlacement v g)
    {home : Fin g→Fin v→Prop} {r : Nat}
    (fixed : ¬Within (hubIncidence home) r (.inr h.guest) (.inl L.target))
    (run : ∀ u,u∉L.ban→¬Within (hubIncidence home) r (.inl L.target) (.inl u)) :
    (L.test h first f C c0 bound).Apart home r := by
  intro u
  refine ⟨?_,?_⟩
  · change BulkGauge.clean (L.layer first u) home r
    unfold layer
    split
    next => split <;> simp [BulkGauge.clean,BulkGauge.wires]
    next => simp [BulkGauge.clean,BulkGauge.wires]
  · intro a m bad
    have running := run u (L.probe_unbanned first u m)
    have rev (z : Within (hubIncidence home) r (.inl u) (.inl L.target)) : False :=
      running (radius_reverse (hub_incidence_symm home) z)
    rcases L.probe first u m with a₂|a₂ <;>
      simp only [PairWithin,BulkWinner.pair,a₂] at bad <;>
      rcases bad with ⟨j,k⟩|⟨j,k⟩
    all_goals first | exact fixed j | exact fixed k | exact running j | exact running k | exact rev j | exact rev k

end BulkLink

namespace PinLibrary
variable (S : PinLibrary P) (K : Nat)
    {H : List (HubPlacement v g)} (A : BulkHubOffer P H)

/-- Each column is separated at the literal sampler radius, provided
that radius is used by the precommitted board palette. -/
theorem separated_cleared {r : Nat} (enough : r≤S.reach) {q} (m : q∈S.columns K A) :
    q.Far (rosterHome S.roster) r := by
  obtain ⟨h,y,first,X,b,f,rfl⟩ := S.every K A m
  apply BulkTip.far
  unfold probe
  apply BulkLink.cleared_separated
  · intro near
    exact b.2.2 (S.ground.inside _ y (radius_widen enough near))
  · intro u ban near
    apply ban
    exact List.mem_flatMap.mpr ⟨y,b.2.1,S.ground.inside _ u (radius_widen enough near)⟩

end PinLibrary
end BHPT.AtomPrep.PinMerge

namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Coins Nibble FamilyAnchorState PinSample
variable {v g K n w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r : Nat) (D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)

/-- Static catalogue from the original repaired-law roster; no draws,
crop-dependent labels or eventual matching occur in its definition. -/
noncomputable def nativePinLibrary : PinLibrary (T.colors.bulkPaint t scale protect) where
  ink := SColorScale.ink
  roster := X.hub
  reach := r
  ground := X.scaffoldPalette.ground X.hub r
  floor := C.jointFloor
  positive := C.joint_floor.1
  small := (publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin).probability
  supply := T.colors.ink_supply t scale protect _
  p := J.seat.p
  writers := J.book.writers J.v0 J.b0 J.b1 J.m1 J.k0 J.gap
  amp := α
  one := α1

variable (offer : BulkHubOffer (T.colors.bulkPaint t scale protect) X.hub)

noncomputable def nativePinColumns :=
  (nativePinLibrary T t scale protect r D₀ b α α1 rate cap thin).columns K offer

/-- These are the actual additional Y columns in the simultaneous
colour sampler. Appending them preserves every previously enrolled test.
The exact length term is included in the same global catalogue cap. -/
theorem native_pin_columns_enroll (d Q S j : Nat) (v2 : 2≤v) (kh : K+1≤v)
    (piles : ∀ h∈X.hub,v≤Q*h.pins)
    (coeff : (Q:Rat)*(α^3*C.jointFloor⁻¹)≤(S:Rat))
    (reach : 4*(t*(d+1))+2≤r)
    (hubs : X.hub.length≤v^j) (Y : List (BulkColumn v g 5))
    (CY : ∀ q∈Y,q.Calibrated S)
    (FY : ∀ q∈Y,q.Far (rosterHome X.hub) (4*(t*(d+1))+2))
    (m : Nat) (m3 : 3≤m) (arity : ∀ q∈Y,q.arity+1≤m) :
    let P := nativePinColumns T t scale protect r D₀ b α α1 rate cap thin offer
    (Y++P).length≤Y.length+v^(j+(1+(1+(1+(2*K+(2+K)))))) ∧
    (∀ q∈Y++P,q.Calibrated S ∧ q.Far (rosterHome X.hub) (4*(t*(d+1))+2) ∧ q.arity+1≤m) := by
  intro P
  let L := nativePinLibrary T t scale protect r D₀ b α α1 rate cap thin
  have sizes := J.book.writers_size J.v0 J.b0 J.b1 J.m1 J.k0 J.gap
  have len : P.length≤v^(j+(1+(1+(1+(2*K+(2+K)))))) :=
    L.poly_size K offer v2 hubs kh (Nat.le_of_eq sizes)
  refine ⟨by rw [List.length_append]; exact Nat.add_le_add_left len _,?_⟩
  intro q mem
  rcases List.mem_append.mp mem with old|fresh
  · exact ⟨CY q old,FY q old,arity q old⟩
  exact ⟨L.calibrated K offer Q S piles coeff fresh,L.separated_cleared K offer reach fresh,
    by rw [L.arity K offer fresh]; exact m3⟩

variable {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p : Rat} {good : D.Sound} {A P : NativeAnchorState D v O E} {W : List (Fin g)}
    (run : NativeAnchorRun good p A W) {hist : Trace v} (reached : run.Reaches P hist)
    (empty : ∀ i,(A.cur.A i).1=0)
    (gfar : P.cur.GuestFar) (home : P.cur.S.fixedHubs=X.hub)
    (rad : r≤P.cur.S.radius)

/-- The earlier catalogue's receipt is the actual report's pinned primary
column, including the optional ordinary physical edge. The only colour
sample used is the one whose mixed-column list includes nativePinColumns. -/
theorem settled_pin_observed {L : Fin g→Nat} (cost : D.Costed w v L)
    (M : BulkSelection offer) (δ e ε μ : Rat)
    (win : BulkWindow (publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
      (BulkGauge.state _ M.d M.k M.ω) M.σ δ e ε μ)
    (profile : offer.profile=J.book.pin.O)
    (Y : List (BulkColumn v g 5))
    (rows : ∀ q∈Y++nativePinColumns T t scale protect r D₀ b α α1 rate cap thin offer,
      q.Read (T.colors.bulkPaint t scale protect) M.d M.k M.ω M.σ δ e)
    (i : Fin g) (y : Fin v) :
    let H := provisionalPressureBoard T t scale protect r run reached empty gfar home rad
      cost D₀ b α α1 rate cap thin (BulkGauge.state _ M.d M.k M.ω) M.σ δ e ε μ win
    let Q := H.census i y _ H.plain_coeffs
    Q.factor≠0→Q.Observed X M δ e := by
  intro H Q live
  have eq := settled_pinSeed_eq T t scale protect r run reached empty gfar home rad
    cost D₀ b α α1 rate cap thin (BulkGauge.state _ M.d M.k M.ω) M.σ δ e ε μ win
  have source (a : Fin D.jobs.length) : (H.cell a).source=J.seat.law a :=
    congrFun (congrArg (fun S : BulkSeed R v 5 => S.law) eq) a
  have typed : BulkReport.Typed (B:=H) X offer J.book J.b0 J.b1 J.m1 := ⟨profile,source⟩
  exact Q.observed_book X M J.book J.b0 J.b1 J.m1 J.k0 J.gap typed rfl
    (nativePinLibrary T t scale protect r D₀ b α α1 rate cap thin) rfl
    (fun q m=>rows q (List.mem_append_right _ m)) live


/-- The signed conditional mean of the live census is paid by the
real Y-column receipt and the uniform numeric toll, not an assumed
conditional-mean estimate for each report. -/
theorem settled_pin_forecast {L L' : Fin g→Nat} (cost : D.Costed w v L)
    (M : BulkSelection offer) (δ e ε μ : Rat)
    (win : BulkWindow (publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
      (BulkGauge.state _ M.d M.k M.ω) M.σ δ e ε μ)
    (profile : offer.profile=J.book.pin.O)
    (Y : List (BulkColumn v g 5))
    (rows : ∀ q∈Y++nativePinColumns T t scale protect r D₀ b α α1 rate cap thin offer,
      q.Read (T.colors.bulkPaint t scale protect) M.d M.k M.ω M.σ δ e)
    {Y₀ : List (Fin v)} {r₀ k : Nat} (mask : offer.mask=X.actualPinPool Y₀ r₀)
    {u C₀ bill : Rat} (ready : U.Ready L' w v k u C₀) (bill0 : 0≤bill)
    (small : PinFill.base v J.a J.M≤1/4)
    {Q D₁ s : Nat} (low : ∀ h : X.HostHub,v≤Q*h.val.pins)
    (degree : ∀ h∈X.hub,(oldNeighbors M.old h.site).length≤D₁)
    (skel : ∀ j,(M.sk j).length≤s)
    (z0 : 0≤M.ζ)
    (price : M.limit Q (M.guardCap D₀ D₁ s) (3*((D₀+1)^r+(b+2*(D₀+1)^r)))
      α C.jointFloor J.M e δ (PinFill.cost v J.a J.M)≤bill)
    (i : Fin g) (y : Fin v) :
    let H := provisionalPressureBoard T t scale protect r run reached empty gfar home rad
      cost D₀ b α α1 rate cap thin (BulkGauge.state _ M.d M.k M.ω) M.σ δ e ε μ win
    let Q := H.census i y _ H.plain_coeffs
    Q.factor≠0 → Box (X.forecast (M.namedStock mask) (Q.scaledRow v)) (6*bill) := by
  intro H Q live
  have obs := settled_pin_observed T t scale protect r D₀ b α α1 rate cap thin offer
    run reached empty gfar home rad cost M δ e ε μ win profile Y rows i y live
  have eq := settled_pinSeed_eq T t scale protect r run reached empty gfar home rad
    cost D₀ b α α1 rate cap thin (BulkGauge.state _ M.d M.k M.ω) M.σ δ e ε μ win
  have source (a : Fin D.jobs.length) : (H.cell a).source=J.seat.law a :=
    congrFun (congrArg (fun S : BulkSeed R v 5 => S.law) eq) a
  have typed : BulkReport.Typed (B:=H) X offer J.book J.b0 J.b1 J.m1 := ⟨profile,source⟩
  have sparse : H.Sparse := fun x=>Nat.le_trans (thin x) (Nat.le_add_right _ _)
  have p0 : 0≤J.M := Rat.le_trans (by decide) J.m1
  have test := Q.test_book X M J.book J.b0 J.b1 J.m1 typed small obs sparse low cap degree skel
    z0 p0 win.loss price
  have capProfile (h : X.HostHub) (y : Fin v) : Box (offer.profile h.val.site y) J.M := by
    rw [profile]
    exact J.book.pin.absolute _ _
  exact Q.forecast_test X M mask rfl rfl J.M δ e bill p0 capProfile win.loss bill0 ready cost J.same test


open TerminalMoments

/-- Run the original joint colour selection with the literal union of
the existing column tests and the pin library. Return the actual
BulkSelection object before drawing ordered pin copies: the forecast
and the later signed pin cards thus see exactly the same tape. -/
theorem sample_pin_columns_and_degrees
    (d Q h G j S j₀ : Nat) (δ e s lo : Rat)
    (G2 : 2≤G) (δ0 : 0<δ) (z0 : 0<C.ζ) (z1 : C.ζ≤1) (δsmall : δ≤C.ζ/8)
    (large : v≥bulkCylinderSampleCutoff h G j δ)
    (mask : offer.mask=actualPinMask X.hub T.old T.sk J.book.pin.exceptional T.radius)
    (low : ∀ a∈X.hub,v≤Q*a.pins)
    (t0 : 0<t) (s0 : 0≤s) (s1 : s≤1) (lo0 : 0≤lo)
    (lo1 : lo≤((1:Rat)/2)*(s-2*s^(d+1))) (e0 : 0≤e) (es : e≤C.ζ/8)
    (gain : 1-e≤((2^t:Nat):Rat)*lo^t)
    (sym : ∀ x y,T.colors.ideal x y=T.colors.ideal y x) (tag : Fin 5) (guests : g≤2*v)
    (jobs : List (AtomTupleForecast v g 5)) (Y : List (BulkColumn v g 5))
    (count : jobs.length+X.hub.length+(Y.length+v^(j₀+(1+(1+(1+(2*K+(2+K)))))))+2*v≤v^h)
    (S0 : 0<S) (degreeCal : 2*(D₀+1)≤S) (norm : B.scale*offer.upper≤(S:Rat))
    (cal : ∀ a∈jobs,((v^a.free:Nat):Rat)*a.range≤(S:Rat))
    (calY : ∀ q∈Y,q.Calibrated S) (farY : ∀ q∈Y,q.Far (rosterHome X.hub) (4*(t*(d+1))+2))
    (poly : let z := G*(v.log2.log2+1)^j
        6≤2^z ∧ D₀+1≤2^z ∧ Q+1≤2^z ∧ t≤z ∧ d+1≤z ∧ S≤2^z ∧
        (∀ q∈jobs,q.tags.length+1≤2^z) ∧ (∀ q∈Y,q.arity+1≤2^z) ∧ D₀+2≤2^z)
    (v2 : 2≤v) (kh : K+1≤v) (reach : 4*(t*(d+1))+2≤r)
    (hubs : X.hub.length≤v^j₀)
    (coeff : (Q:Rat)*(α^3*C.jointFloor⁻¹)≤(S:Rat))
    (bands : ∀ a∈X.hub,Box
      ((a.pins:Rat)⁻¹*expectation (fun _=>1-C.ρ) (allNativePorts v g) (B.forecast t (rosterHubTest a))-(1+C.ζ)) (C.ζ/2))
    (far : ∀ a∈jobs,∀ W∈labelTuples v a.free,a.legal W=true→(a.tagsAt W).Pairwise fun x y =>
      ¬PairWithin (hubIncidence (rosterHome X.hub)) (4*(t*(d+1))+2)
        (atomPair (literalPort x.1)) (atomPair (literalPort y.1))) :
    ∃ M : BulkSelection offer,
      M.d=d ∧ M.ζ=C.ζ ∧ M.old=T.old ∧ M.sk=T.sk ∧ M.Z=J.book.pin.exceptional ∧ M.radius=T.radius ∧
      M.k∈outcomes (allNativePorts v g) ∧ M.ω∈outcomes (planAddresses (B.prepared t M.k).colored.length t) ∧
      M.σ∈outcomes (colorTapeAddresses (T.colors.stock t scale protect) (allNativePorts v g)) ∧
      (∀ a∈jobs,Box
        (scoreOf (a.colorRows (T.colors.stock t scale protect) (fun u => B.portState t M.d M.k u M.ω)) M.σ-
          a.predictedTaggedMass B t (T.colors.stock t scale protect) (allNativePorts v g) (fun _=>1-C.ρ))
        (3*δ+((v^a.free:Nat):Rat)*(a.range*((a.tags.length:Rat)*e)))) ∧
      (∀ q∈Y++nativePinColumns T t scale protect r D₀ b α α1 rate cap thin offer,
        q.Read (T.colors.bulkPaint t scale protect) M.d M.k M.ω M.σ δ e) ∧
      (∀ x,(offer.incomingColumn D₀ cap tag x).Read (T.colors.bulkPaint t scale protect) M.d M.k M.ω M.σ δ e) ∧
      (∀ y,C.leaf*anchorSum (T.colors.ideal y)-TerminalDegreeProbe.fee C v δ e≤
        ((rawTerminalGraph (T.colors.bulkPaint t scale protect)
          (fun u=>B.portState t M.d M.k u M.ω) M.σ 1).degree y:Rat)) := by
  let Z := Y++nativePinColumns T t scale protect r D₀ b α α1 rate cap thin offer
  obtain ⟨A1,A2,A3,A4,A5,A6,A7,A8,A9⟩ := poly
  obtain ⟨len, ready⟩ := native_pin_columns_enroll T t scale protect r D₀ b α α1 rate cap thin
    offer d Q S j₀ v2 kh low coeff reach hubs Y calY farY _ (Nat.le_trans (by decide : 3≤6) A1) A8
  have fit : jobs.length+X.hub.length+Z.length+2*v≤v^h :=
    Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left len _) _) count
  obtain ⟨keep,hk,ω,hw,σ,hs,quota,obs,⟨cols,incoming⟩,printed⟩ :=
    sample_hubs_and_printed_degrees h G j G2 δ C.ζ δ0 z0 z1 δsmall large
      X.hub offer.active offer.unique B offer.named offer.mask offer.profile offer.lines offer.mass
      offer.upper offer.upper0 offer.limit D₀ Q cap low t d t0 s lo e s0 s1 lo0 lo1 e0 es gain
      C T.colors scale protect sym offer tag guests jobs Z fit S S0 degreeCal norm cal
      (fun q m=>(ready q m).1) (fun q m=>(ready q m).2.1)
      ⟨A1,A2,A3,A4,A5,A6,A7,fun q m=>(ready q m).2.2,A9⟩ bands far
  have upper (a : HubPlacement v g) (m : a∈X.hub) :
      (a.pins:Rat)⁻¹*(B.selectedHubCount t d keep (rosterHubTest a) ω:Rat)≤1+2*C.ζ := by
    have pin := Rat.natCast_pos.mpr (offer.active a m)
    have u := (quota a m).2
    rw [native_hub_selected_copies_length] at u
    apply Rat.le_of_mul_le_mul_left _ pin
    rw [←Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt pin),Rat.one_mul,Rat.mul_comm]
    exact u
  have pp : 0<1-C.ρ := by grind
  have p1 : 1-C.ρ≤1 := by have p := C.ρ0; grind
  let M := BulkSelection.uniform (A:=offer) d keep ω σ (1-C.ρ) C.ζ rfl pp p1 (by grind) scale
    T.old T.sk J.book.pin.exceptional T.radius mask (fun a m=>(quota a m).1) upper
  exact ⟨M,rfl,rfl,rfl,rfl,rfl,rfl,hk,hw,hs,obs,cols,incoming,printed⟩

end BHPT.AtomPrep.AtomDecomposition.Expansion
