module
public import BHPT.SolMarkedPrinted

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Coins Nibble FamilyAnchorState PinSample
variable {v g K n w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r : Nat) (D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)

variable (offer : BulkHubOffer (T.colors.bulkPaint t scale protect) X.hub)

open TerminalMoments

theorem sample_pin_columns_degrees_and_extra
    (d Q h G j S j₀ : Nat) (δ e s lo : Rat)
    (G2 : 2≤G) (δ0 : 0<δ) (z0 : 0<C.ζ) (z1 : C.ζ≤1) (δsmall : δ≤C.ζ/8)
    (large : v≥bulkCylinderSampleCutoff h G j δ)
    (mask : offer.mask=actualPinMask X.hub T.old T.sk J.book.pin.exceptional T.radius)
    (low : ∀ a∈X.hub,v≤Q*a.pins)
    (t0 : 0<t) (s0 : 0≤s) (s1 : s≤1) (lo0 : 0≤lo)
    (lo1 : lo≤((1:Rat)/2)*(s-2*s^(d+1))) (e0 : 0≤e) (es : e≤C.ζ/8)
    (gain : 1-e≤((2^t:Nat):Rat)*lo^t)
    (sym : ∀ x y,T.colors.ideal x y=T.colors.ideal y x) (tag : Fin 5) (guests : g≤2*v)
    (extra : BulkKeep v g→Prop)
    (outer : OuterKeepHook v g (8*h) (sampleScale v) (fun _=>1-C.ρ) δ extra)
    (jobs : List (AtomTupleForecast v g 5)) (Y : List (BulkColumn v g 5))
    (sheet : List (ExtraTapeRows v g 5))
    (sheetFit : let paint := T.colors.bulkPaint t scale protect
        ∀ z∈sheet,VerifiedReadBudget (allNativePorts v g) (z.outer paint) (sampleScale v) ∧
      (∀ k,VerifiedReadBudget (planAddresses (bulkPlanSize paint k) t)
        (z.middle paint d k) (sampleScale v)) ∧
      (∀ k ω,VerifiedReadBudget (colorTapeAddresses (T.colors.stock t scale protect) (allNativePorts v g))
        (z.late paint d k ω) (sampleScale v)))
    (count : jobs.length+X.hub.length+(Y.length+v^(j₀+(1+(1+(1+(2*K+(2+K)))))))+2*v+sheet.length≤v^h)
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
      extra M.k ∧ M.k∈outcomes (allNativePorts v g) ∧ M.ω∈outcomes (planAddresses (B.prepared t M.k).colored.length t) ∧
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
          (fun u=>B.portState t M.d M.k u M.ω) M.σ 1).degree y:Rat)) ∧
      (let paint := T.colors.bulkPaint t scale protect
       ∀ z∈sheet,GoodRead (allNativePorts v g) (fun _=>1-C.ρ) δ M.k (z.outer paint) ∧
        GoodRead (planAddresses (bulkPlanSize paint M.k) t) (planProb s) δ M.ω
          (z.middle paint d M.k) ∧
        GoodRead (colorTapeAddresses (T.colors.stock t scale protect) (allNativePorts v g))
          (colorTapeProb (T.colors.stock t scale protect)) δ M.σ (z.late paint d M.k M.ω)) ∧
      M.p=1-C.ρ ∧ M.q=1-C.ρ := by
  let Z := Y++nativePinColumns T t scale protect r D₀ b α α1 rate cap thin offer
  obtain ⟨A1,A2,A3,A4,A5,A6,A7,A8,A9⟩ := poly
  obtain ⟨len, ready⟩ := native_pin_columns_enroll T t scale protect r D₀ b α α1 rate cap thin
    offer d Q S j₀ v2 kh low coeff reach hubs Y calY farY _ (Nat.le_trans (by decide : 3≤6) A1) A8
  have fit : jobs.length+X.hub.length+Z.length+2*v+sheet.length≤v^h :=
    Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left len _) _) _) count
  obtain ⟨keep,hk,ex,ω,hw,σ,hs,quota,obs,⟨cols,incoming⟩,printed,marked⟩ :=
    sample_hubs_printed_and_extra h G j G2 δ C.ζ δ0 z0 z1 δsmall large
      X.hub offer.active offer.unique B offer.named offer.mask offer.profile offer.lines offer.mass
      offer.upper offer.upper0 offer.limit D₀ Q cap low t d t0 s lo e s0 s1 lo0 lo1 e0 es gain
      C T.colors scale protect sym offer tag guests extra outer jobs Z sheet sheetFit fit S S0 degreeCal norm cal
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
  exact ⟨M,rfl,rfl,rfl,rfl,rfl,rfl,ex,hk,hw,hs,obs,cols,incoming,printed,marked,rfl,rfl⟩

end BHPT.AtomPrep.AtomDecomposition.Expansion
