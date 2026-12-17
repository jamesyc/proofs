module
public import BHPT.PathCaseAColorBank

@[expose] public section

namespace BHPT.PathCase.RawThin
open BHPT.AtomPrep BHPT.AtomPrep.PinMerge BHPT.Coins BHPT.Nibble BHPT.TerminalMoments BHPT.AtomPrep.PinColor
variable {v g c : Nat}

/-- The registered P3 chooser supplies a real chosen bank, not just
unattached readouts: this same M is the input to select_original_prior_pins.
Put the complete pre-enrolled prior menu in Y, with the existing observers. -/
theorem sample_p3_bank (K Q : Nat) (δ : Rat) (δ0 : 0<δ)
    (big : matchingSizeCut K δ 1≤Q) (H : List (HubPlacement v g)) (P : BulkPaint v g c)
    (A : BulkHubOffer P H)
    (D : Nat) (degree : ∀ x,(rosterIncidence H x).length≤D)
    (d : Nat) (n0 : 0<P.rounds) (u lo e : Rat)
    (u0 : 0≤u) (u1 : u≤1) (lo0 : 0≤lo) (low : lo≤((1:Rat)/2)*(u-2*u^(d+1)))
    (e0 : 0≤e) (gain : 1-e≤((2^P.rounds:Nat):Rat)*lo^P.rounds)
    (pA pB ζ : Rat) (keep : P.keepRate=shoreKeep pA pB)
    (p0 : 0<pA) (p1 : pA≤1) (q0 : 0<pB) (q1 : pB≤1)
    (ζ0 : 0<ζ) (ζ1 : ζ≤1) (scale : P.bank.scale=inflationPair pA pB ζ)
    (δsmall : δ≤ζ/8) (esmall : e≤ζ/8)
    (old : List (Edge v)) (sk : Fin g→List (Fin v)) (Z : List (Fin v)) (r : Nat)
    (mask : A.mask=actualPinMask H old sk Z r)
    (bands : ∀ h∈H,Box ((h.pins:Rat)⁻¹*expectation P.keepRate (allNativePorts v g)
      (P.bank.forecast P.rounds (rosterHubTest h))-(1+ζ)) (ζ/2))
    (L : LeafRoster v g) (excluded : Fin v→Fin v→Bool)
    (R : List (RawQuery v g)) (q ρ : Rat) (rates : Fin g→Rat)
    (J : List (AtomTupleForecast v g c)) (Y : List (BulkColumn v g c)) (X : List (P3Read v g c))
    (outer : OuterKeepHook v g K Q P.keepRate δ (P3Outer L excluded R P X δ q ρ rates))
    (count : J.length+H.length+(Y.length+X.length)≤Q^K)
    (M : Rat) (M0 : 0≤M)
    (cal : ∀ t∈J,((v^t.free:Nat):Rat)*t.range≤M)
    (outerFit : ∀ t∈J,TupleCreditFits Q (t.widthCap D M,t.totalCap D M))
    (mergeFit : ∀ t∈J,TupleCreditFits Q (t.mergeCredit P.rounds d D))
    (colorFit : ∀ t∈J,TupleCreditFits Q t.colorCredit)
    (hubOuter : ∀ a∈installedRosterOffers H A.active,
      VerifiedReadBudget (allNativePorts v g) (a.outerRows P.bank P.rounds) Q)
    (hubInner : ∀ k,∀ a∈installedRosterOffers H A.active,let t := P.bank.hubOfferTest P.rounds k a
      TupleCreditFits Q (t.rowCredit (2^P.rounds) P.rounds d,t.totalCredit (2^P.rounds) P.rounds d))
    (ordinary : ∀ y∈Y,VerifiedReadBudget (allNativePorts v g) (y.early P) Q ∧
      (∀ k,VerifiedReadBudget (planAddresses (bulkPlanSize P k) P.rounds) (y.middle P d k) Q) ∧
      (∀ k ω,VerifiedReadBudget (colorTapeAddresses P.stock (allNativePorts v g)) (y.late P d k ω) Q))
    (paint : ∀ t∈X,
      (∀ k,VerifiedReadBudget (planAddresses (bulkPlanSize P k) P.rounds) (t.column.middle P d k) Q) ∧
      (∀ k ω,VerifiedReadBudget (colorTapeAddresses P.stock (allNativePorts v g))
        (t.column.late P d k ω) Q))
    (farY : ∀ y∈Y,y.Far (rosterHome H) (4*(P.rounds*(d+1))+2))
    (far : ∀ t∈J,∀ T∈labelTuples v t.free,t.legal T=true→(t.tagsAt T).Pairwise fun x y =>
      ¬PairWithin (hubIncidence (rosterHome H)) (4*(P.rounds*(d+1))+2)
          (atomPair (literalPort x.1)) (atomPair (literalPort y.1))) :
    ∃ m : BulkSelection A,∃ h : P3Outer L excluded R P X δ q ρ rates m.k,
      m.d=d ∧ m.ζ=ζ ∧ m.old=old ∧ m.sk=sk ∧ m.Z=Z ∧ m.radius=r ∧
      (∀ t∈J,Box (scoreOf (t.colorRows P.stock (BulkGauge.state P m.d m.k m.ω)) m.σ-
        t.predictedTaggedMass P.bank P.rounds P.stock (allNativePorts v g) P.keepRate)
        (3*δ+((v^t.free:Nat):Rat)*(t.range*((t.tags.length:Rat)*e)))) ∧
      (∀ y∈Y,y.Read P m.d m.k m.ω m.σ δ e) ∧
      (∀ t∈X,Box (scoreOf (h.extraLate m.d m.ω t) m.σ-
        expectation (probability q ρ rates) (coordinates v g) (scoreOf (t.early P)))
        (3*δ+e*((List.finRange t.column.count).map fun i=>
          if paidMarks t.markers h.tape i then (t.column.coeff i).abs else 0).sum)) := by
  have cnt : J.length+(installedRosterOffers H A.active).length+(Y.length+X.length)≤Q^K := by
    simpa only [installedRosterOffers,List.length_map,List.length_attach] using count
  have law : ∀ x,0≤P.keepRate x∧P.keepRate x≤1 := by
    rw [keep]
    exact shore_keep_bounds pA pB (Rat.le_of_lt p0) p1 (Rat.le_of_lt q0) q1
  obtain ⟨k,_,h,ω,_,σ,_,hub,tuples,columns,extra⟩ :=
    sample_p3 K Q δ δ0 big H P A.named D degree d n0 u lo e u0 u1 lo0 low e0 gain law
      L excluded R q ρ rates J (installedRosterOffers H A.active) Y X outer cnt M M0 A.order cal
      outerFit mergeFit colorFit hubOuter hubInner ordinary paint farY far
  let b := A.fromPathHubRows d k ω σ pA pB ζ δ e _ keep p0 p1 q0 q1 ζ0 ζ1 scale
    δsmall esmall gain old sk Z r mask bands hub
  exact ⟨b,h,rfl,rfl,rfl,rfl,rfl,rfl,tuples,columns,extra⟩

end BHPT.PathCase.RawThin
