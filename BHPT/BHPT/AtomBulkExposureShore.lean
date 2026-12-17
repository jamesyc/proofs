module
public import BHPT.AtomBulkFinishExposure
public import BHPT.AtomHubSurplusShore
public import BHPT.AtomColorForecastShore

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor

/-- After the fixed old skeleton is embedded, a real bank, the
controlled guard/rounding costs, and ordinary-tag legality yield
one actual paid free-pin allocation and the jointly realized ordinary
tag rows. There is no assumed hub forecast or selected-slot list. -/
theorem bulk_exposure_at_cutoff_shore (K C j : Nat) (C2 : 2≤C) (δ ζ F₀ : Rat) (F0 : 0≤F₀)
    (δ0 : 0<δ) (ζ0 : 0<ζ) (ζ1 : ζ≤1) (δsmall : δ≤ζ/8) :
    ∀ {v g c : Nat},v≥bulkExposureCutoff K C j δ ζ F₀→
      ∀ (H : List (HubPlacement v g)) (_pos : ∀ h∈H,0<h.pins) (_nd : (H.map hubKey).Nodup)
      (B : NativeBank v g) (_named : B.named (rosterHome H))
      (old : List (Edge v)) (_distinct : old.Nodup) (skeleton : Fin g→List (Fin v)) (Z : List (Fin v)) (radius : Nat)
      (O : Fin v→Fin v→Rat)
      (_lines : B.lines=(rosterPins H (actualPinMask H old skeleton Z radius)).map RosterPin.line)
      (_mass : ∀ a∈rosterPins H (actualPinMask H old skeleton Z radius),B.mass a.line=rosterBase O a.hub a.tip)
      (K₀ : Rat) (_K0 : 0≤K₀)
      (_cap : ∀ h∈H,∀ y,actualPinMask H old skeleton Z radius h y=true→O h.site y≤K₀)
      (_bounds : ∀ h∈H,∀ y,Box (O h.site y) F₀)
      (_normO : ∀ h∈H,anchorSum (O h.site)=(v:Rat))
      (D P : Nat) (_degree : ∀ x,(rosterIncidence H x).length≤D) (_low : ∀ h∈H,v≤P*h.pins)
      (n d : Nat) (_n0 : 0<n) (s lo e pA pB : Rat) (_s0 : 0≤s) (_s1 : s≤1)
      (_pA0 : 0<pA) (_pA1 : pA≤1) (_pB0 : 0<pB) (_pB1 : pB≤1) (_scale : B.scale=inflationPair pA pB ζ)
      (_lo0 : 0≤lo) (_lo1 : lo≤((1:Rat)/2)*(s-2*s^(d+1))) (_e0 : 0≤e) (_ε : e≤ζ/8)
      (_gain : 1-e≤((2^n:Nat):Rat)*lo^n)
      (_guard : ∀ h∈H,(guardTargets H old skeleton Z radius h).length≤2^(C*(v.log2.log2+1)^j))
      (_round : (P:Rat)≤ζ/4*((2^n:Nat):Rat))
      (stock : NativePort v g→ColorStock c) (J : List (AtomTupleForecast v g c))
      (Y : List (BulkColumn v g c)) (_count : J.length+H.length+Y.length≤v^K) (S : Nat) (_S0 : 0<S)
      (_norm : B.scale*K₀≤(S:Rat)) (_cal : ∀ t∈J,((v^t.free:Nat):Rat)*t.range≤(S:Rat))
      (_calY : ∀ y∈Y,y.Calibrated S)
      (_farY : ∀ y∈Y,y.Far (rosterHome H) (4*(n*(d+1))+2))
      (_poly : let z := C*(v.log2.log2+1)^j
        c+1≤2^z ∧ D+1≤2^z ∧ P+1≤2^z ∧ n≤z ∧ d+1≤z ∧ S≤2^z ∧ (∀ t∈J,t.tags.length+1≤2^z) ∧
        (∀ y∈Y,y.arity+1≤2^z))
      (_far : ∀ t∈J,∀ T∈labelTuples v t.free,t.legal T=true→(t.tagsAt T).Pairwise fun u w =>
        ¬PairWithin (hubIncidence (rosterHome H)) (4*(n*(d+1))+2)
          (atomPair (literalPort u.1)) (atomPair (literalPort w.1))),
      ∃ keep∈outcomes (allNativePorts v g),∃ ω∈outcomes (planAddresses (B.prepared n keep).colored.length n),
        ∃ σ∈outcomes (colorTapeAddresses stock (allNativePorts v g)),
          ∃ A : ActualHubAllocation H (actualPinMask H old skeleton Z radius),
          (∀ h j,∃ k∈nativeHubSelectedCopies B n d keep ω h.val,
            let e := (B.prepared n keep).colored[k.val].1
            A.assigned h j=B.fiberName (rosterHome H) _named n keep k ∧
              keep (left e)=true ∧ keep (right e)=true) ∧
          ((old++A.physicalEdges).Nodup ∧ (old++A.physicalEdges).length=old.length+(H.map HubPlacement.pins).sum) ∧
          (∀ h∈H,h.pins≤B.selectedHubCount n d keep (rosterHubTest h) ω ∧
            (h.pins:Rat)⁻¹*(B.selectedHubCount n d keep (rosterHubTest h) ω:Rat)≤1+2*ζ) ∧
          (∀ t∈J,Box
            (scoreOf (t.colorRows stock (fun u => B.portState n d keep u ω)) σ-
              t.predictedTaggedMass B n stock (allNativePorts v g) (shoreKeep pA pB))
            (3*δ+((v^t.free:Nat):Rat)*(t.range*((t.tags.length:Rat)*e)))) ∧
          (let paint : BulkPaint v g c := ⟨B,n,stock,shoreKeep pA pB⟩
           ∀ y∈Y,Box (scoreOf (y.late paint d keep ω) σ-y.Estimate paint)
              (3*δ+y.cost paint*e)) := by
  have guardMargin := bulk_guard_from_cutoff C j F₀ ζ F0 ζ0
  intro v g c large H pos nd B names old distinct skeleton Z radius O lines mass K₀ K0 cap bounds normO
    D P degree low n d n0 s lo e pA pB s0 s1 pA0 pA1 pB0 pB1 scale l0 l1 e0 ε gain guards round stock J Y count S S0 norm cal calY farY poly far
  unfold bulkExposureCutoff at large
  have v0 : 0<v := Nat.lt_of_lt_of_le (by decide : 0<16) (Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)) large)
  have hmargin (h : HubPlacement v g) (m : h∈H) :
      ((guardTargets H old skeleton Z radius h).length:Rat)*F₀*(1+ζ)≤ζ/4*(v:Rat) := by
    exact guardMargin v (Nat.le_trans (Nat.le_max_right ..) large)
      _ (guards h m)
  have bands (h : HubPlacement v g) (m : h∈H) :
      Box ((h.pins:Rat)⁻¹*expectation (shoreKeep pA pB) (allNativePorts v g)
        (B.forecast n (rosterHubTest h))-(1+ζ)) (ζ/2) := by
    have lr := Rat.natCast_le_natCast.mpr (low h m)
    rw [Rat.natCast_mul] at lr
    exact actual_hub_surplus_shore v0 B H old skeleton Z radius
      O h (pos h m) nd m lines mass F₀ F0 (bounds h m) (normO h m) n pA pB ζ pA0 pA1 pB0 pB1
      (Rat.le_of_lt ζ0) scale (hmargin h m)
      (Rat.le_trans lr (Rat.mul_le_mul_of_nonneg_right round Rat.natCast_nonneg))
  obtain ⟨keep,hk,ω,hw,σ,hs,quota,tags⟩ := sample_actual_hubs_and_columns K C j C2 δ ζ δ0 ζ0 ζ1 δsmall (Nat.le_trans (Nat.le_max_left ..) large)
    H pos nd B names (actualPinMask H old skeleton Z radius) O lines mass K₀ K0 cap D P degree low
    n d n0 s lo e s0 s1 l0 l1 e0 ε gain stock (shoreKeep pA pB) (shore_keep_bounds pA pB (Rat.le_of_lt pA0) pA1 (Rat.le_of_lt pB0) pB1)
    J Y count S S0 norm cal calY farY poly bands far
  obtain ⟨allocation,origin⟩ := chosen_hub_copies_with_provenance H _ nd B names lines n d keep ω
    (fun h m => (quota h m).1)
  refine ⟨keep,hk,ω,hw,σ,hs,allocation,?_,allocation.adds_exact_physical_stock old skeleton Z radius nd distinct,
    quota,tags⟩
  intro h j
  obtain ⟨k,m,p⟩ := origin h j
  exact ⟨k,m,p,B.colored_ports_available n keep k⟩


end BHPT.AtomPrep.PinMerge
