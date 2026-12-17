module
public import BHPT.SolMarkedCochoice

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor

theorem sample_actual_hubs_with_incoming_and_extra (K C j : Nat) (C2 : 2≤C) (δ ζ : Rat)
    (δ0 : 0<δ) (ζ0 : 0<ζ) (ζ1 : ζ≤1) (δsmall : δ≤ζ/8) :
    ∀ {v g c : Nat},v≥bulkCylinderSampleCutoff K C j δ→
      ∀ (H : List (HubPlacement v g)) (_pos : ∀ h∈H,0<h.pins) (_nd : (H.map hubKey).Nodup)
      (B : NativeBank v g) (_named : B.named (rosterHome H)) (M : HubPlacement v g→Fin v→Bool)
      (O : Fin v→Fin v→Rat) (_lines : B.lines=(rosterPins H M).map RosterPin.line)
      (_mass : ∀ a∈rosterPins H M,B.mass a.line=rosterBase O a.hub a.tip)
      (K₀ : Rat) (_K0 : 0≤K₀) (_cap : ∀ h∈H,∀ y,M h y=true→O h.site y≤K₀)
      (D P : Nat) (_degree : ∀ x,(rosterIncidence H x).length≤D) (_low : ∀ h∈H,v≤P*h.pins)
      (n d : Nat) (_n0 : 0<n) (s lo e : Rat) (_s0 : 0≤s) (_s1 : s≤1)
      (_lo0 : 0≤lo) (_lo1 : lo≤((1:Rat)/2)*(s-2*s^(d+1))) (_e0 : 0≤e) (_ε : e≤ζ/8)
      (_gain : 1-e≤((2^n:Nat):Rat)*lo^n)
      (stock : NativePort v g→ColorStock c) (p : NativePort v g→Rat) (_pB : ∀ a,0≤p a∧p a≤1)
      (offer : BulkHubOffer (⟨B,n,stock,p⟩ : BulkPaint v g c) H)
      (tag : Fin c) (_guests : g≤2*v)
      (extra : BulkKeep v g→Prop) (_outer : OuterKeepHook v g (8*K) (sampleScale v) p δ extra)
      (J : List (AtomTupleForecast v g c)) (Y : List (BulkColumn v g c))
      (sheet : List (ExtraTapeRows v g c))
      (_sheetFit : let paint := (⟨B,n,stock,p⟩ : BulkPaint v g c)
        ∀ z∈sheet,VerifiedReadBudget (allNativePorts v g) (z.outer paint) (sampleScale v) ∧
        (∀ k,VerifiedReadBudget (planAddresses (bulkPlanSize paint k) n)
          (z.middle paint d k) (sampleScale v)) ∧
        (∀ k ω,VerifiedReadBudget (colorTapeAddresses stock (allNativePorts v g))
          (z.late paint d k ω) (sampleScale v)))
      (_count : J.length+H.length+Y.length+v+sheet.length≤v^K) (S : Nat) (_S0 : 0<S) (_degreeCal : 2*(D+1)≤S)
      (_norm : B.scale*K₀≤(S:Rat)) (_cal : ∀ t∈J,((v^t.free:Nat):Rat)*t.range≤(S:Rat))
      (_calY : ∀ y∈Y,y.Calibrated S)
      (_farY : ∀ y∈Y,y.Far (rosterHome H) (4*(n*(d+1))+2))
      (_poly : let z := C*(v.log2.log2+1)^j
        c+1≤2^z ∧ D+1≤2^z ∧ P+1≤2^z ∧ n≤z ∧ d+1≤z ∧ S≤2^z ∧ (∀ t∈J,t.tags.length+1≤2^z) ∧
        (∀ y∈Y,y.arity+1≤2^z) ∧ D+2≤2^z)
      (_bands : ∀ h∈H,Box
        ((h.pins:Rat)⁻¹*expectation p (allNativePorts v g) (B.forecast n (rosterHubTest h))-(1+ζ)) (ζ/2))
      (_far : ∀ t∈J,∀ T∈labelTuples v t.free,t.legal T=true→(t.tagsAt T).Pairwise fun u w =>
        ¬PairWithin (hubIncidence (rosterHome H)) (4*(n*(d+1))+2)
          (atomPair (literalPort u.1)) (atomPair (literalPort w.1))),
      ∃ keep∈outcomes (allNativePorts v g),extra keep ∧ ∃ ω∈outcomes (planAddresses (B.prepared n keep).colored.length n),
        ∃ σ∈outcomes (colorTapeAddresses stock (allNativePorts v g)),
          (∀ h∈H,h.pins≤B.selectedHubCount n d keep (rosterHubTest h) ω ∧
            ((nativeHubSelectedCopies B n d keep ω h).length:Rat)≤(1+2*ζ)*(h.pins:Rat)) ∧
          (∀ t∈J,Box
            (scoreOf (t.colorRows stock (fun u => B.portState n d keep u ω)) σ-
              t.predictedTaggedMass B n stock (allNativePorts v g) p)
            (3*δ+((v^t.free:Nat):Rat)*(t.range*((t.tags.length:Rat)*e)))) ∧
          (let paint : BulkPaint v g c := ⟨B,n,stock,p⟩
           (∀ y∈Y,Box (scoreOf (y.late paint d keep ω) σ-y.Estimate paint)
              (3*δ+y.cost paint*e)) ∧
           ∀ x, let y := offer.incomingColumn D _degree tag x
             Box (scoreOf (y.late paint d keep ω) σ-y.Estimate paint)
                (3*δ+y.cost paint*e)) ∧
          (let paint := (⟨B,n,stock,p⟩ : BulkPaint v g c)
           ∀ z∈sheet,GoodRead (allNativePorts v g) p δ keep (z.outer paint) ∧
            GoodRead (planAddresses (bulkPlanSize paint keep) n) (planProb s) δ ω
              (z.middle paint d keep) ∧
            GoodRead (colorTapeAddresses stock (allNativePorts v g)) (colorTapeProb stock) δ σ
              (z.late paint d keep ω)) := by
  intro v g c large H pos nd B names M O lines mass K₀ K0 cap D P degree low n d n0 s lo e s0 s1 l0 l1 e0 ε gain
    stock p pB offer tag guests extra outer J Y sheet sheetFit count S S0 degreeCal norm cal calY farY poly bands far
  let R := offer.incomingMenu D degree tag
  let reach := 4*(n*(d+1))+2
  have rcal : ∀ y∈R,y.Calibrated S := by
    intro y m
    have ⟨a,b,c⟩ := (offer.incoming_menu_ready D degree tag guests reach y m).1
    have x := Rat.natCast_le_natCast.mpr degreeCal
    exact ⟨a,Rat.le_trans b x,Rat.le_trans c x⟩
  have rfar : ∀ y∈R,y.Far (rosterHome H) reach := fun y m =>
    (offer.incoming_menu_ready D degree tag guests reach y m).2.1
  have rnum : R.length=v := offer.incoming_menu_size D degree tag
  have room : J.length+H.length+((Y++R).length+sheet.length)≤v^K := by
    rw [List.length_append,rnum]; omega
  have cal' : ∀ y∈Y++R,y.Calibrated S := fun y m=>
    (List.mem_append.mp m).elim (calY y) (rcal y)
  have far' : ∀ y∈Y++R,y.Far (rosterHome H) reach := fun y m=>
    (List.mem_append.mp m).elim (farY y) (rfar y)
  obtain ⟨cb,Db,Pb,nb,db,Sb,tb,yb,rb⟩ := poly
  have read' (y : BulkColumn v g c) (m : y∈Y++R) :
      y.arity+1≤2^(C*(v.log2.log2+1)^j) := by
    rcases List.mem_append.mp m with u|u
    · exact yb y u
    · rw [(offer.incoming_menu_ready D degree tag guests reach y u).2.2]
      exact rb
  obtain ⟨keep,hk,ex,ω,hw,σ,hs,quota,tags,rows,marked⟩ :=
    sample_actual_hubs_and_extra_columns K C j C2 δ ζ δ0 ζ0 ζ1 δsmall large
      H pos nd B names M O lines mass K₀ K0 cap D P degree low n d n0 s lo e s0 s1 l0 l1 e0 ε gain
      stock p pB extra outer J (Y++R) sheet sheetFit room S S0 norm cal cal' far'
      ⟨cb,Db,Pb,nb,db,Sb,tb,read'⟩ bands far
  refine ⟨keep,hk,ex,ω,hw,σ,hs,?_,tags,⟨?_,?_⟩,marked⟩
  · intro h m
    have u := quota h m
    refine ⟨u.1,?_⟩
    rw [native_hub_selected_copies_length]
    have hp : 0<(h.pins:Rat) := Rat.natCast_pos.mpr (pos h m)
    have inv := Rat.mul_inv_cancel _ (Rat.ne_of_gt hp)
    have e := Rat.mul_le_mul_of_nonneg_left u.2 (Rat.le_of_lt hp)
    grind
  · intro y m
    exact rows y (List.mem_append_left _ m)
  · intro x
    exact rows _ (List.mem_append_right _ (offer.incoming_menu_mem D degree tag x))

end BHPT.AtomPrep.PinMerge
