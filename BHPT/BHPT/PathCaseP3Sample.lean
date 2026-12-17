module
public import BHPT.PathCaseP3Outer

@[expose] public section

/-! One joint witness, not separate favorable samples, for the raw
A1/A2 queries, original native material, and the P3 marked readouts. -/
namespace BHPT.PathCase.RawThin
open BHPT.AtomPrep BHPT.AtomPrep.PinMerge BHPT.Coins BHPT.Nibble
variable {v g c : Nat}

theorem sample_p3 (K Q : Nat) (δ : Rat) (δ0 : 0<δ)
    (big : matchingSizeCut K δ 1≤Q) (H : List (HubPlacement v g)) (P : BulkPaint v g c)
    (names : P.bank.named (rosterHome H))
    (D : Nat) (degree : ∀ x,(rosterIncidence H x).length≤D)
    (d : Nat) (n0 : 0<P.rounds) (u lo e : Rat)
    (u0 : 0≤u) (u1 : u≤1) (lo0 : 0≤lo) (low : lo≤((1:Rat)/2)*(u-2*u^(d+1)))
    (e0 : 0≤e) (gain : 1-e≤((2^P.rounds:Nat):Rat)*lo^P.rounds)
    (law : ∀ x,0≤P.keepRate x∧P.keepRate x≤1)
    (L : LeafRoster v g) (excluded : Fin v→Fin v→Bool)
    (R : List (RawQuery v g)) (q ρ : Rat) (rates : Fin g→Rat)
    (J : List (AtomTupleForecast v g c)) (A : List (NativeHubOffer v g)) (Y : List (BulkColumn v g c))
    (X : List (P3Read v g c))
    (outer : OuterKeepHook v g K Q P.keepRate δ (P3Outer L excluded R P X δ q ρ rates))
    (count : J.length+A.length+(Y.length+X.length)≤Q^K)
    (M : Rat) (M0 : 0≤M) (v0 : 0<v)
    (cal : ∀ t∈J,((v^t.free:Nat):Rat)*t.range≤M)
    (outerFit : ∀ t∈J,TupleCreditFits Q (t.widthCap D M,t.totalCap D M))
    (mergeFit : ∀ t∈J,TupleCreditFits Q (t.mergeCredit P.rounds d D))
    (colorFit : ∀ t∈J,TupleCreditFits Q t.colorCredit)
    (hubOuter : ∀ a∈A,VerifiedReadBudget (allNativePorts v g) (a.outerRows P.bank P.rounds) Q)
    (hubInner : ∀ keep,∀ a∈A,let t := P.bank.hubOfferTest P.rounds keep a
      TupleCreditFits Q (t.rowCredit (2^P.rounds) P.rounds d,t.totalCredit (2^P.rounds) P.rounds d))
    (ordinary : ∀ y∈Y,VerifiedReadBudget (allNativePorts v g) (y.early P) Q ∧
      (∀ k,VerifiedReadBudget (planAddresses (bulkPlanSize P k) P.rounds) (y.middle P d k) Q) ∧
      (∀ k ω,VerifiedReadBudget (colorTapeAddresses P.stock (allNativePorts v g))
        (y.late P d k ω) Q))
    (paint : ∀ t∈X,
      (∀ k,VerifiedReadBudget (planAddresses (bulkPlanSize P k) P.rounds) (t.column.middle P d k) Q) ∧
      (∀ k ω,VerifiedReadBudget (colorTapeAddresses P.stock (allNativePorts v g))
        (t.column.late P d k ω) Q))
    (farY : ∀ y∈Y,y.Far (rosterHome H) (4*(P.rounds*(d+1))+2))
    (far : ∀ t∈J,∀ T∈labelTuples v t.free,t.legal T=true→(t.tagsAt T).Pairwise fun x y =>
      ¬PairWithin (hubIncidence (rosterHome H)) (4*(P.rounds*(d+1))+2)
          (atomPair (literalPort x.1)) (atomPair (literalPort y.1))) :
    ∃ k∈outcomes (allNativePorts v g),∃ h : P3Outer L excluded R P X δ q ρ rates k,
    ∃ w∈outcomes (planAddresses (bulkPlanSize P k) P.rounds),
    ∃ σ∈outcomes (colorTapeAddresses P.stock (allNativePorts v g)),
      (∀ a∈A,Box (a.unit*P.bank.forecast P.rounds a.line k-
          a.unit*expectation P.keepRate (allNativePorts v g) (P.bank.forecast P.rounds a.line)) δ ∧
        a.unit*(((2^P.rounds:Nat):Rat)*lo^P.rounds*P.bank.forecast P.rounds a.line k)-δ≤
          a.unit*(P.bank.selectedHubCount P.rounds d k a.line w:Rat) ∧
        a.unit*(P.bank.selectedHubCount P.rounds d k a.line w:Rat)≤a.unit*P.bank.forecast P.rounds a.line k+δ) ∧
      (∀ t∈J,Box (scoreOf (t.colorRows P.stock (fun z => P.bank.portState P.rounds d k z w)) σ-
        t.predictedTaggedMass P.bank P.rounds P.stock (allNativePorts v g) P.keepRate)
        (3*δ+((v^t.free:Nat):Rat)*(t.range*((t.tags.length:Rat)*e)))) ∧
      (∀ y∈Y,Box (scoreOf (y.late P d k w) σ-y.Estimate P) (3*δ+y.cost P*e)) ∧
      (∀ t∈X,Box (scoreOf (h.extraLate d w t) σ-
        expectation (probability q ρ rates) (coordinates v g) (scoreOf (t.early P)))
        (3*δ+e*((List.finRange t.column.count).map fun i=>
          if paidMarks t.markers h.tape i then (t.column.coeff i).abs else 0).sum)) := by
  let E := P3Outer L excluded R P X δ q ρ rates
  obtain ⟨k,hk,h,w,hw,σ,hσ,hubs,tuples,columns,_,added⟩ :=
    joint_column_rows_with_conditioned K δ δ0 Q big H P.bank names D degree P.rounds d n0 u lo e
      u0 u1 lo0 low e0 gain P.stock P.keepRate law E outer J A Y [] X
      (fun k h t => P3Outer.extraMiddle (k:=k) (P:=P) h d t)
      (fun k h w t=>P3Outer.extraLate (k:=k) (P:=P) h d w t)
      (by simpa only [List.length_nil,Nat.add_zero] using count) (by
        dsimp only
        intro k h t m
        refine ⟨(P3Outer.middle_budget (P:=P) h d Q t).mpr ((paint t m).1 k),?_⟩
        intro w
        exact (P3Outer.late_budget (P:=P) h d Q w t).mpr ((paint t m).2 k w))
      M M0 v0 cal outerFit mergeFit colorFit hubOuter hubInner ordinary
      (by dsimp only; intros z m; cases m) farY far
  refine ⟨k,hk,h,w,hw,σ,hσ,hubs,tuples,columns,?_⟩
  intro t m
  exact h.transfer d t m w σ u lo e u0 u1 lo0 low e0 gain (added t m).1 (added t m).2

end BHPT.PathCase.RawThin
