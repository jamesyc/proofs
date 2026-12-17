module
public import BHPT.SolMarkedIncoming

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor TerminalMoments TerminalMoments.TerminalDegreeProbe

theorem sample_hubs_printed_and_extra (K C j : Nat) (C2 : 2≤C) (δ ζ : Rat)
    (δ0 : 0<δ) (ζ0 : 0<ζ) (ζ1 : ζ≤1) (δsmall : δ≤ζ/8) :
    ∀ {v g : Nat},v≥bulkCylinderSampleCutoff K C j δ→
      ∀ (H : List (HubPlacement v g)) (_pos : ∀ h∈H,0<h.pins) (_nd : (H.map hubKey).Nodup)
      (B : NativeBank v g) (_named : B.named (rosterHome H)) (M : HubPlacement v g→Fin v→Bool)
      (O : Fin v→Fin v→Rat) (_lines : B.lines=(rosterPins H M).map RosterPin.line)
      (_mass : ∀ a∈rosterPins H M,B.mass a.line=rosterBase O a.hub a.tip)
      (K₀ : Rat) (_K0 : 0≤K₀) (_cap : ∀ h∈H,∀ y,M h y=true→O h.site y≤K₀)
      (D P : Nat) (_degree : ∀ x,(rosterIncidence H x).length≤D) (_low : ∀ h∈H,v≤P*h.pins)
      (n d : Nat) (_n0 : 0<n) (s lo e : Rat) (_s0 : 0≤s) (_s1 : s≤1)
      (_lo0 : 0≤lo) (_lo1 : lo≤((1:Rat)/2)*(s-2*s^(d+1))) (_e0 : 0≤e) (_ε : e≤ζ/8)
      (_gain : 1-e≤((2^n:Nat):Rat)*lo^n)
      (A : SColorScale) (T : SColorTargets B A)
      (scale : B.scale=inflation (1-A.ρ) A.ζ) (protect : A.ρ<1)
      (_sym : ∀ x z,T.ideal x z=T.ideal z x)
      (offer : BulkHubOffer (T.bulkPaint n scale protect) H)
      (tag : Fin 5) (_guests : g≤2*v)
      (extra : BulkKeep v g→Prop) (_outer : OuterKeepHook v g (8*K) (sampleScale v) (fun _=>1-A.ρ) δ extra)
      (J : List (AtomTupleForecast v g 5)) (Y : List (BulkColumn v g 5))
      (sheet : List (ExtraTapeRows v g 5))
      (_sheetFit : let paint := T.bulkPaint n scale protect
        ∀ z∈sheet,VerifiedReadBudget (allNativePorts v g) (z.outer paint) (sampleScale v) ∧
        (∀ k,VerifiedReadBudget (planAddresses (bulkPlanSize paint k) n)
          (z.middle paint d k) (sampleScale v)) ∧
        (∀ k ω,VerifiedReadBudget (colorTapeAddresses (T.stock n scale protect) (allNativePorts v g))
          (z.late paint d k ω) (sampleScale v)))
      (_count : J.length+H.length+Y.length+2*v+sheet.length≤v^K) (S : Nat) (_S0 : 0<S) (_degreeCal : 2*(D+1)≤S)
      (_norm : B.scale*K₀≤(S:Rat)) (_cal : ∀ t∈J,((v^t.free:Nat):Rat)*t.range≤(S:Rat))
      (_calY : ∀ y∈Y,y.Calibrated S)
      (_farY : ∀ y∈Y,y.Far (rosterHome H) (4*(n*(d+1))+2))
      (_poly : let z := C*(v.log2.log2+1)^j
        5+1≤2^z ∧ D+1≤2^z ∧ P+1≤2^z ∧ n≤z ∧ d+1≤z ∧ S≤2^z ∧ (∀ t∈J,t.tags.length+1≤2^z) ∧
        (∀ y∈Y,y.arity+1≤2^z) ∧ D+2≤2^z)
      (_bands : ∀ h∈H,Box
        ((h.pins:Rat)⁻¹*expectation (fun _=>1-A.ρ) (allNativePorts v g) (B.forecast n (rosterHubTest h))-(1+ζ)) (ζ/2))
      (_far : ∀ t∈J,∀ T∈labelTuples v t.free,t.legal T=true→(t.tagsAt T).Pairwise fun u w =>
        ¬PairWithin (hubIncidence (rosterHome H)) (4*(n*(d+1))+2)
          (atomPair (literalPort u.1)) (atomPair (literalPort w.1))),
      ∃ keep∈outcomes (allNativePorts v g),extra keep ∧ ∃ ω∈outcomes (planAddresses (B.prepared n keep).colored.length n),
        ∃ σ∈outcomes (colorTapeAddresses (T.stock n scale protect) (allNativePorts v g)),
          (∀ h∈H,h.pins≤B.selectedHubCount n d keep (rosterHubTest h) ω ∧
            ((nativeHubSelectedCopies B n d keep ω h).length:Rat)≤(1+2*ζ)*(h.pins:Rat)) ∧
          (∀ t∈J,Box
            (scoreOf (t.colorRows (T.stock n scale protect) (fun u => B.portState n d keep u ω)) σ-
              t.predictedTaggedMass B n (T.stock n scale protect) (allNativePorts v g) (fun _=>1-A.ρ))
            (3*δ+((v^t.free:Nat):Rat)*(t.range*((t.tags.length:Rat)*e)))) ∧
          (let paint := T.bulkPaint n scale protect
           (∀ y∈Y,Box (scoreOf (y.late paint d keep ω) σ-y.Estimate paint)
              (3*δ+y.cost paint*e)) ∧
           (∀ x, let y := offer.incomingColumn D _degree tag x
             Box (scoreOf (y.late paint d keep ω) σ-y.Estimate paint)
                (3*δ+y.cost paint*e))) ∧
            (let st : BulkStatus v g := fun u=>B.portState n d keep u ω
            ∀ y,A.leaf*anchorSum (T.ideal y)-TerminalDegreeProbe.fee A v δ e≤
              ((rawTerminalGraph (T.bulkPaint n scale protect) st σ 1).degree y:Rat)) ∧
          (let paint := T.bulkPaint n scale protect
           ∀ z∈sheet,GoodRead (allNativePorts v g) (fun _=>1-A.ρ) δ keep (z.outer paint) ∧
            GoodRead (planAddresses (bulkPlanSize paint keep) n) (planProb s) δ ω
              (z.middle paint d keep) ∧
            GoodRead (colorTapeAddresses (T.stock n scale protect) (allNativePorts v g)) (colorTapeProb (T.stock n scale protect)) δ σ
              (z.late paint d keep ω)) := by
  intro v g large H pos nd B names M O lines mass K₀ K0 cap D P degree low n d n0 s lo e s0 s1 l0 l1 e0 ε gain
    A T scale protect sym offer tag guests extra outer J Y sheet sheetFit count S S0 degreeCal norm cal calY farY poly bands far
  have v0 : 0<v := by
    have hv : 0<bulkCylinderSampleCutoff K C j δ := by
      unfold bulkCylinderSampleCutoff
      exact Nat.lt_of_lt_of_le (by decide : 0<16) (Nat.le_max_left _ _)
    exact Nat.lt_of_lt_of_le hv large
  let R := TerminalDegreeProbe.menu g v0
  let reach := 4*(n*(d+1))+2
  have fresh (y : BulkColumn v g 5) (m : y∈R) :
      y.Calibrated S ∧ y.Far (rosterHome H) reach ∧ y.arity=1 := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    have ⟨⟨a,b,c⟩,f⟩ := TerminalDegreeProbe.ready x (1:Fin 5) v0 (rosterHome H) reach
    have p := Rat.natCast_le_natCast.mpr (show 1≤S from S0)
    exact ⟨⟨a,Rat.le_trans b p,Rat.le_trans c p⟩,f,rfl⟩
  have room : J.length+H.length+(Y++R).length+v+sheet.length≤v^K := by
    simp only [List.length_append,R,TerminalDegreeProbe.menu,List.length_map,List.length_finRange]
    omega
  have cal' : ∀ y∈Y++R,y.Calibrated S := fun y m=>
    (List.mem_append.mp m).elim (calY y) (fun t=>(fresh y t).1)
  have far' : ∀ y∈Y++R,y.Far (rosterHome H) reach := fun y m=>
    (List.mem_append.mp m).elim (farY y) (fun t=>(fresh y t).2.1)
  obtain ⟨cb,Db,Pb,nb,db,Sb,tb,yb,rb⟩ := poly
  have read' (y : BulkColumn v g 5) (m : y∈Y++R) :
      y.arity+1≤2^(C*(v.log2.log2+1)^j) := by
    rcases List.mem_append.mp m with u|u
    · exact yb y u
    · rw [(fresh y u).2.2]
      exact Nat.le_trans (by decide : 1+1≤5+1) cb
  have pB (_ : NativePort v g) : 0≤1-A.ρ ∧ 1-A.ρ≤1 := by
    have r := A.ρ0
    grind
  obtain ⟨keep,hk,ex,ω,hw,σ,hs,quota,tags,⟨rows,inc⟩,marked⟩ :=
    sample_actual_hubs_with_incoming_and_extra K C j C2 δ ζ δ0 ζ0 ζ1 δsmall large
      H pos nd B names M O lines mass K₀ K0 cap D P degree low n d n0 s lo e s0 s1 l0 l1 e0 ε gain
      (T.stock n scale protect) (fun _=>1-A.ρ) pB offer tag guests extra outer J (Y++R) sheet sheetFit room S S0 degreeCal norm cal cal' far'
      ⟨cb,Db,Pb,nb,db,Sb,tb,read',rb⟩ bands far
  exact ⟨keep,hk,ex,ω,hw,σ,hs,quota,tags,⟨(fun y m=>rows y (List.mem_append_left _ m)),inc⟩,
    read_menu v0 T n scale protect sym d keep ω σ δ e e0 (fun y m=>rows y (List.mem_append_right _ m)),marked⟩
end BHPT.AtomPrep.PinMerge
