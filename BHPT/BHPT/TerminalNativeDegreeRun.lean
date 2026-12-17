module
public import BHPT.TerminalNativeHubBands
public import BHPT.TerminalPrintedEnroll
public import BHPT.TerminalPrintedCalibration

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Coins Nibble PinMerge PinColor TerminalMoments
variable {g v K : Nat} {F : Family g} {U : AtomDecomposition F K}
variable (X : U.Scaffold v)

/-- The two physical degree catalogues share the original pre-pin
sampling run. The subsequent ordered pin injection uses precisely
those same selected copies and leaves the printed graph unchanged. -/
theorem sample_and_pay_degrees {β : Type} {n E : Nat} {a M : Rat} {Q : LoadProfile v}
    (book : RosterJointBook X.hub n E a M Q) (Ebound : E≤admissionLimit X.bound.fixedDegree)
    {B : NativeBank v g} {A : SColorScale} (T : SColorTargets B A)
    (scale : B.scale=inflation (1-A.ρ) A.ζ) (protect : A.ρ<1)
    (sym : ∀ x y,T.ideal x y=T.ideal y x)
    (h t d L C j J : Nat) (h1 : 1≤h) (C2 : 2≤C) (t0 : 0<t)
    (offer : BulkHubOffer (T.bulkPaint t scale protect) X.hub)
    (profile : offer.profile=book.pin.O) (mask : offer.mask=X.actualPinPool book.pin.exceptional X.bound.radius)
    (M0 : 0≤M) (upper : offer.upper≤M) (hosts : g≤2*v)
    (room : ∀ y,hostPinLoad X.hub y≤v)
    (low : ∀ h∈X.hub,v≤L*h.pins)
    (round : (L:Rat)≤A.ζ/4*((2^t:Nat):Rat))
    (s lo e δ ε : Rat) (s0 : 0≤s) (s1 : s≤1) (lo0 : 0≤lo)
    (lo1 : lo≤((1:Rat)/2)*(s-2*s^(d+1))) (e0 : 0≤e) (es : e≤A.ζ/8)
    (gain : 1-e≤((2^t:Nat):Rat)*lo^t)
    (δ0 : 0<δ) (δs : δ≤A.ζ/8) (ε0 : 0<ε)
    (fee : A.ζ*(M+1+M/(4*((1-A.ρ)*(1-A.ρ))))≤ε)
    (large : max (bulkCylinderSampleCutoff (h+1) (6*C) j δ)
      (incomingProofCutoff (6*C) j X.bound.fixedDegree J M A.ζ ε)≤v)
    (tag : Fin 5) (jobs : List (AtomTupleForecast v g 5)) (Y : List (BulkColumn v g 5))
    (count : jobs.length+X.hub.length+Y.length≤v^h)
    (S : Nat) (S0 : 0<S) (degreeCal : 2*(X.bound.fixedDegree+1)≤S)
    (norm : B.scale*offer.upper≤(S:Rat))
    (cal : ∀ u∈jobs,((v^u.free:Nat):Rat)*u.range≤(S:Rat))
    (calY : ∀ q∈Y,q.Calibrated S) (farY : ∀ y∈Y,y.Far (rosterHome X.hub) (4*(t*(d+1))+2))
    (poly : let z := C*(v.log2.log2+1)^j
        X.bound.fixedDegree+1≤2^z ∧ X.bound.perGuest+1≤2^z ∧ X.bound.cap+1≤2^z ∧ X.bound.radius≤z ∧
        6≤2^z ∧ L+1≤2^z ∧ t≤z ∧ d+1≤z ∧ S≤2^z ∧
        (∀ u∈jobs,u.tags.length+1≤2^z) ∧ (∀ q∈Y,q.arity+1≤2^z))
    (far : ∀ u∈jobs,∀ W∈labelTuples v u.free,u.legal W=true→(u.tagsAt W).Pairwise fun x y =>
        ¬PairWithin (hubIncidence (rosterHome X.hub)) (4*(t*(d+1))+2)
          (atomPair (literalPort x.1)) (atomPair (literalPort y.1)))
    (tests : List β) (size : tests.length+v≤v^J)
    (test : (F : FrozenHubCopies X.hub offer.mask)→β→List (List F.Copy)→Bool)
    (rare : ∀ k∈outcomes (allNativePorts v g),∀ ω∈outcomes (planAddresses (B.prepared t k).colored.length t),
      ∀ quota : (∀ u∈X.hub,u.pins≤B.selectedHubCount t d k (rosterHubTest u) ω),
      ∀ x∈tests, let P := offer.frozen d k ω quota
        PinSample.jointMean P.stock (fun q=>indicator (test P x q))≤((2:Rat)^dyadicOrder v J)⁻¹) :
    ∃ k∈outcomes (allNativePorts v g),∃ ω∈outcomes (planAddresses (B.prepared t k).colored.length t),
      ∃ σ∈outcomes (colorTapeAddresses (T.stock t scale protect) (allNativePorts v g)),
        ∃ quota : (∀ u∈X.hub,u.pins≤B.selectedHubCount t d k (rosterHubTest u) ω),
        let P := T.bulkPaint t scale protect
        let st : BulkStatus v g := fun u=>B.portState t d k u ω
        let frozen := offer.frozen d k ω quota
        ∃ q,∃ paid : PinSample.Joint frozen.stock q,
          (∀ x∈tests,test frozen x q=false) ∧
          (∀ y,idealPinDegree X.hub book.pin.O y-3*ε*(v:Rat)≤
            ((hostPinLoad X.hub y+(frozen.allocation paid).incomingDegree y:Nat):Rat)) ∧
          (∀ y,A.leaf*anchorSum (T.ideal y)-TerminalDegreeProbe.fee A v δ e≤
            ((rawTerminalGraph P st σ 1).degree y:Rat)) ∧
          (∀ u∈jobs,Box (scoreOf (u.colorRows (T.stock t scale protect) st) σ-
            u.predictedTaggedMass B t (T.stock t scale protect) (allNativePorts v g) (fun _=>1-A.ρ))
            (3*δ+((v^u.free:Nat):Rat)*(u.range*((u.tags.length:Rat)*e)))) ∧
          (∀ y∈Y,Box (scoreOf (y.late P d k ω) σ-y.Estimate P) (3*δ+y.cost P*e)) ∧
          (∀ u j,∃ i∈nativeHubSelectedCopies frozen.bank frozen.n frozen.d frozen.keep frozen.tape u.val,
            (frozen.allocation paid).assigned u j=frozen.copyName i) := by
  let D := X.bound.fixedDegree
  let p : Rat := 1-A.ρ
  let z := C*(v.log2.log2+1)^j
  let z' := (6*C)*(v.log2.log2+1)^j
  have ζ0 : 0<A.ζ := by
    apply Classical.byContradiction
    intro np
    have lt : 0<A.ζ/8 := by grind
    rw [Rat.div_def] at lt
    have a := Rat.mul_le_mul_of_nonneg_right (Rat.not_lt.mp np) (Rat.le_of_lt
      (Rat.inv_pos.mpr (by decide : (0:Rat)<8)))
    grind
  have ζ1 : A.ζ≤1 := by
    let y : Fin v := ⟨0,offer.order⟩
    have a := Rat.le_trans (T.remainderRoom y y).1 (T.remainderRoom y y).2
    have b := A.vacancyPhysical
    have c := A.ρ0
    grind
  have p0 : 0<p := by dsimp [p]; grind
  have p1 : p≤1 := by have r := A.ρ0; dsimp [p]; grind
  obtain ⟨fd,per,cp,rad,cb,Lb,tb,db,Sb,jb,yb⟩ := poly
  have geom := X.source_calibration_poly book Ebound C j (by omega : 0<C) ⟨fd,per,cp,rad⟩
  have big := Nat.le_trans (Nat.le_max_left ..) large
  have later := Nat.le_trans (Nat.le_max_right ..) large
  have gp := (incoming_proof_cutoff_spec (6*C) j D J v M A.ζ ε later).1
  have gpay := X.native_hub_guard_cutoff book Ebound C j (by omega) ⟨fd,per,cp,rad⟩ A.ζ M0 ζ0 gp
  have bands (u : HubPlacement v g) (m : u∈X.hub) :
      Box ((u.pins:Rat)⁻¹*expectation (fun _=>p) (allNativePorts v g)
        (B.forecast t (rosterHubTest u))-(1+A.ζ)) (A.ζ/2) := by
    have lr := Rat.natCast_le_natCast.mpr (low u m)
    rw [Rat.natCast_mul] at lr
    have line : B.lines=(rosterPins X.hub (X.actualPinPool book.pin.exceptional X.bound.radius)).map RosterPin.line := by
      rw [←mask]; exact offer.lines
    have mass := offer.mass
    rw [mask,profile] at mass
    exact actual_hub_surplus_from_guard_and_rounding offer.order B X.hub X.skeletonEdges X.occupied
      book.pin.exceptional X.bound.radius book.pin.O u (offer.active u m) X.hub_key_nd m line mass
      M M0 (book.pin.absolute u.site) (book.pin.normalized u.site) t p A.ζ p0 p1 (Rat.le_of_lt ζ0)
      scale (gpay u m) (Rat.le_trans lr (Rat.mul_le_mul_of_nonneg_right round Rat.natCast_nonneg))
  have v16 : 16≤v := Nat.le_trans (Nat.le_max_left ..) big
  have zz : z'=6*z := by simp [z,z',Nat.mul_assoc]
  have z0 : 0<z := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have zle : z≤z' := by rw [zz]; omega
  have ep := Nat.pow_le_pow_right (show 0<(2:Nat) by decide) zle
  have hd2 : D+2≤2^z' := by
    have f : D+1≤2^z := fd
    have pz : 0<(2:Nat)^z := Nat.pow_pos (by decide)
    have b : D+2≤2*2^z := by omega
    have c : 2*2^z=2^(z+1) := (Nat.pow_succ' ..).symm
    rw [c] at b
    exact Nat.le_trans b (Nat.pow_le_pow_right (by decide) (by rw [zz]; omega))
  obtain ⟨k,hk,ω,hw,σ,hs,quota,marks,col,printed⟩ :=
    sample_hubs_and_printed_degrees (h+1) (6*C) j (by omega) δ A.ζ δ0 ζ0 ζ1 δs big
      X.hub offer.active X.hub_key_nd B offer.named offer.mask offer.profile offer.lines offer.mass
      offer.upper offer.upper0 offer.limit D L geom.1 low t d t0 s lo e s0 s1 lo0 lo1 e0 es gain
      A T scale protect sym offer tag hosts jobs Y (terminal_enrolled_count v h _ _ _ v16 h1 count)
      S S0 degreeCal norm cal calY farY
      ⟨Nat.le_trans cb ep,Nat.le_trans fd ep,Nat.le_trans Lb ep,Nat.le_trans tb zle,Nat.le_trans db zle,
        Nat.le_trans Sb ep,fun u m =>Nat.le_trans (jb u m) ep,fun y m=>Nat.le_trans (yb y m) ep,hd2⟩ bands far
  let q0 := fun u hu => (quota u hu).1
  let f := offer.frozen d k ω q0
  have bounds y x : Box (offer.profile y x) M := by rw [profile]; exact book.pin.absolute y x
  obtain ⟨q,paid,clear,inc,origin⟩ := X.choose_calibrated_pin_degree offer D L (6*C) j J
    (D+X.bound.perGuest) (by omega) hosts geom.1 tag d k ω σ q0 book.pin.exceptional X.bound.radius mask
    M p A.ζ δ e ε M0 p0 p1 ζ0 ζ1 (Rat.le_of_lt δ0) δs e0 es ε0 rfl scale bounds upper
    room low round geom.2.1 geom.2.2 later fee col.2 (fun u m=>(quota u m).2)
    tests (test f) size (rare k hk ω hw q0)
  have phys y : idealPinDegree X.hub book.pin.O y-3*ε*(v:Rat)≤
      ((hostPinLoad X.hub y+(f.allocation paid).incomingDegree y:Nat):Rat) := by
    have u := inc y
    unfold BulkHubOffer.incomingIdeal at u
    rw [profile] at u
    unfold idealPinDegree
    rw [Rat.natCast_add]
    grind
  exact ⟨k,hk,ω,hw,σ,hs,q0,q,paid,clear,phys,printed,marks,col.1,origin⟩

end BHPT.AtomPrep.AtomDecomposition.Scaffold
