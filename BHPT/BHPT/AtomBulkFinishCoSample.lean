module
public import BHPT.AtomBulkFinishColumnReads
public import BHPT.AtomBulkFinishVote
public import BHPT.AtomJointHubAndTags

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor

/-- One common protection, merge, and color outcome for the three
native families of tests. In particular the chosen hub counts and
ordinary tuple tags refer to the *same* frozen pin matching. -/
theorem joint_column_rows (K : Nat) (δ : Rat) (δ0 : 0<δ) :
    ∀ Q≥matchingSizeCut K δ 1,∀ {v g c : Nat} (H : List (HubPlacement v g))
      (B : NativeBank v g) (_named : B.named (rosterHome H))
      (D : Nat) (_degree : ∀ x,(rosterIncidence H x).length≤D)
      (n d : Nat) (_n0 : 0<n) (s lo e : Rat)
      (_s0 : 0≤s) (_s1 : s≤1) (_lo0 : 0≤lo) (_lo1 : lo≤((1:Rat)/2)*(s-2*s^(d+1)))
      (_e0 : 0≤e) (_gain : 1-e≤((2^n:Nat):Rat)*lo^n)
      (stock : NativePort v g→ColorStock c) (p : NativePort v g→Rat) (_pB : ∀ a,0≤p a∧p a≤1)
      (J : List (AtomTupleForecast v g c)) (X : List (NativeHubOffer v g)) (Y : List (BulkColumn v g c))
      (_count : J.length+X.length+Y.length≤Q^K)
      (M : Rat) (_M0 : 0≤M) (_v0 : 0<v)
      (_cal : ∀ t∈J,((v^t.free:Nat):Rat)*t.range≤M)
      (_outerFit : ∀ t∈J,TupleCreditFits Q (t.widthCap D M,t.totalCap D M))
      (_mergeFit : ∀ t∈J,TupleCreditFits Q (t.mergeCredit n d D))
      (_colorFit : ∀ t∈J,TupleCreditFits Q t.colorCredit)
      (_hubOuter : ∀ x∈X,VerifiedReadBudget (allNativePorts v g) (x.outerRows B n) Q)
      (_hubInner : ∀ keep,∀ x∈X,let t := B.hubOfferTest n keep x
        TupleCreditFits Q (t.rowCredit (2^n) n d,t.totalCredit (2^n) n d))
      (_YV : let paint : BulkPaint v g c := ⟨B,n,stock,p⟩
        ∀ y∈Y,VerifiedReadBudget (allNativePorts v g) (y.early paint) Q ∧
        (∀ k,VerifiedReadBudget (planAddresses (bulkPlanSize paint k) n)
          (y.middle paint d k) Q) ∧
        (∀ k ω,VerifiedReadBudget (colorTapeAddresses stock (allNativePorts v g))
          (y.late paint d k ω) Q))
      (_YF : ∀ y∈Y,y.Far (rosterHome H) (4*(n*(d+1))+2))
      (_far : ∀ t∈J,∀ T∈labelTuples v t.free,t.legal T=true→(t.tagsAt T).Pairwise fun u w =>
        ¬PairWithin (hubIncidence (rosterHome H)) (4*(n*(d+1))+2)
          (atomPair (literalPort u.1)) (atomPair (literalPort w.1))),
      ∃ keep∈outcomes (allNativePorts v g),∃ ω∈outcomes (planAddresses (B.prepared n keep).colored.length n),
        ∃ σ∈outcomes (colorTapeAddresses stock (allNativePorts v g)),
        (∀ x∈X,Box (x.unit*B.forecast n x.line keep-
          x.unit*expectation p (allNativePorts v g) (B.forecast n x.line)) δ ∧
          x.unit*(((2^n:Nat):Rat)*lo^n*B.forecast n x.line keep)-δ≤
            x.unit*(B.selectedHubCount n d keep x.line ω:Rat) ∧
          x.unit*(B.selectedHubCount n d keep x.line ω:Rat)≤x.unit*B.forecast n x.line keep+δ) ∧
        (∀ t∈J,Box
          (scoreOf (t.colorRows stock (fun u => B.portState n d keep u ω)) σ-
            t.predictedTaggedMass B n stock (allNativePorts v g) p)
          (3*δ+((v^t.free:Nat):Rat)*(t.range*((t.tags.length:Rat)*e)))) ∧
        (let paint : BulkPaint v g c := ⟨B,n,stock,p⟩
         ∀ y∈Y,Box (scoreOf (y.late paint d keep ω) σ-y.Estimate paint)
            (3*δ+y.cost paint*e)) := by
  intro Q big v g c H B names D degree n d n0 s lo e s0 s1 l0 l1 e0 gain stock p pB J X Y count M M0 v0
    cal outerFit mergeFit colorFit hubOuter hubInner YV YF far
  let paint : BulkPaint v g c := ⟨B,n,stock,p⟩
  let U := allNativePorts v g
  have Uod : U.Nodup := addresses_nodup _ _
  have Uall (z : NativePort v g) : z∈U := address_mem z
  let home := rosterHome H
  let E := rosterIncidence H
  have cov : ∀ {a b},hubIncidence home a b→b∈E a := roster_incidence_coverage H
  let OR := fun t : AtomTupleForecast v g c => t.reads B n stock
  let HR := fun x : NativeHubOffer v g => x.outerRows B n
  have OB (t : AtomTupleForecast v g c) (m : t∈J) : VerifiedReadBudget U (OR t) Q := by
    have a := t.credit_bounds B home names E cov D degree U Uod n stock M v0 (cal t m)
    have w : 0≤t.widthCap D M := Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg M0)
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))
    exact read_budget_of_envelope U (OR t) Q _ _ w a.1 a.2 (outerFit t m)
  obtain ⟨keep,hkeep,oe,he,ey⟩ := choose_three_read_banks K δ δ0 Q big U p J X Y OR HR
    (fun y => y.early paint) Uod (fun a _ => pB a) count OB hubOuter (fun y m => (YV y m).1)
  let L := planAddresses (B.prepared n keep).colored.length n
  let MR := fun t : AtomTupleForecast v g c => t.mergeRows B n d keep stock
  let HM := fun x : NativeHubOffer v g => (B.hubOfferTest n keep x).family (B.prepared n keep).plan d
  have MB (t : AtomTupleForecast v g c) (m : t∈J) : VerifiedReadBudget L (MR t) Q :=
    read_budget_of_envelope L (MR t) Q _ _ (Rat.mul_nonneg Rat.natCast_nonneg t.range0)
      (t.merge_width_bound B home names n d keep stock E D cov degree)
      (t.merge_total_bound B n d keep stock) (mergeFit t m)
  have HB (x : NativeHubOffer v g) (m : x∈X) : VerifiedReadBudget L (HM x) Q := by
    let t := B.hubOfferTest n keep x
    have a := selected_copy_family_credit (B.prepared n keep).plan d (2^n)
      (protected_plan_degree (B.prepared n keep) (B.live_nonneg keep) (B.live_cap keep))
      t.weight t.bound t.bound0 t.range t.copies t.distinct
    exact read_budget_of_envelope L (HM x) Q _ _ (Rat.mul_nonneg Rat.natCast_nonneg t.bound0)
      a.1 a.2 (hubInner keep x m)
  obtain ⟨ω,hω,me,mh,my⟩ := choose_three_read_banks K δ δ0 Q big L (planProb s) J X Y MR HM
    (fun y => y.middle paint d keep)
    (plan_addresses_nodup ..) (fun a _ => tagged_law s s0 s1 a.2) count MB HB
    (fun y m => (YV y m).2.1 keep)
  let A := colorTapeAddresses stock U
  let st := fun u => B.portState n d keep u ω
  let CR := fun t : AtomTupleForecast v g c => t.colorRows stock st
  have CB (t : AtomTupleForecast v g c) (m : t∈J) : VerifiedReadBudget A (CR t) Q :=
    read_budget_of_envelope A (CR t) Q _ _ (Rat.mul_nonneg Rat.natCast_nonneg t.range0)
      (t.color_width_bound stock st) (t.color_total_bound stock st U Uod) (colorFit t m)
  have colorCount : J.length+([] : List Unit).length+Y.length≤Q^K := by
    simp only [List.length_nil,Nat.add_zero]
    omega
  obtain ⟨σ,hσ,ce,_,cy⟩ := choose_three_read_banks K δ δ0 Q big A (colorTapeProb stock)
    J ([] : List Unit) Y CR (fun _ => []) (fun y => y.late paint d keep ω)
    (color_tape_addresses_nodup stock U Uod) (fun a _ => color_tape_probability stock a)
      colorCount CB (by simp) (fun y m => (YV y m).2.2 keep ω)
  refine ⟨keep,hkeep,ω,hω,σ,hσ,?_,?_,?_⟩
  · intro x xm
    have q := he x xm
    have w := mh x xm
    unfold GoodRead at q w
    have r : scoreOf (HR x)=fun u => x.unit*B.forecast n x.line u :=
      funext (x.outer_rows_score B n)
    rw [r,exp_scale] at q
    have r2 : scoreOf (HM x)=fun u => x.unit*(B.selectedHubCount n d keep x.line u:Rat) :=
      funext (fun u => native_hub_count_score B n d keep x.line u x.unit x.unit_nonneg)
    rw [r2,exp_scale] at w
    have fc := B.hub_count_forecast n d x.line keep s lo s0 s1 l0 l1
    have l := Rat.mul_le_mul_of_nonneg_left fc.1 x.unit_nonneg
    have u := Rat.mul_le_mul_of_nonneg_left fc.2 x.unit_nonneg
    exact ⟨q,by have z := w.1; grind,by have z := w.2; grind⟩
  · intro t tm
    have c₁ := ce t tm
    unfold GoodRead at c₁
    have dist (T : List (Fin v)) (m : T∈labelTuples v t.free) (ok : t.legal T=true) :
      ((t.tagsAt T).map Prod.fst).Nodup :=
      List.pairwise_map.mpr ((far t tm T m ok).imp (fun {a b} z eq => by
        apply z
        change a.1=b.1 at eq
        rw [eq]
        exact pair_self _ _ _))
    have ca : expectation (colorTapeProb stock) A (scoreOf (CR t))=scoreOf (MR t) ω :=
      t.actual_color_to_merge B n d keep stock U Uod (fun _ _ _ u _ => Uall u.1) dist ω
    rw [ca] at c₁
    have w := t.conditional_forecast_close B home names n d s lo e s0 s1 l0 l1 e0 gain keep stock (far t tm)
    have early (T : List (Fin v)) (m : T∈labelTuples v t.free) (ok : t.legal T=true) :
        (t.tagsAt T).Pairwise fun u z => ¬PairWithin (hubIncidence home) 4
          (atomPair (literalPort u.1)) (atomPair (literalPort z.1)) :=
      (far t tm T m ok).imp (fun h a => h (pair_widen (by
        have z : 0<n*(d+1) := Nat.mul_pos n0 (Nat.succ_pos d)
        omega) a))
    have ideal := t.outer_mean_product B home names n stock U Uod p (fun _ _ _ _ _ a _ => Uall a) early
    have p := c₁.add ((me t tm).add (w.add (oe t tm)))
    rw [ideal] at p
    unfold AtomTupleForecast.predictedTaggedMass
    exact ⟨by have a := p.1; grind,by have a := p.2; grind⟩

  · dsimp only
    intro y m
    exact y.transfer paint d keep home names (YF y m) n0 s lo e δ s0 s1 l0 l1 e0 gain ω σ
      (ey y m) (my y m) (cy y m)

end BHPT.AtomPrep.PinMerge
