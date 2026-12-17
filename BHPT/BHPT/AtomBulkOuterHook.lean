module
public import BHPT.TerminalMarkBank
public import BHPT.AtomBulkFinishVote
public import BHPT.AtomJointHubAndTags

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor


/-- The outer outcome is allowed to carry additional observations
on its actual protection tape (possibly extended with independent
coordinates). All later merge and color draws retain this witness. -/
def OuterKeepHook (v g K Q : Nat) (p : NativePort v g→Rat) (δ : Rat)
    (extra : (NativePort v g→Bool)→Prop) : Prop :=
  let U := allNativePorts v g
  ∀ (L : List (List (RangedRead (NativePort v g)))), L.length≤Q^K →
    (∀ t∈L,VerifiedReadBudget U t Q) →
    ∃ keep∈outcomes U,extra keep ∧ ∀ t∈L,GoodRead U p δ keep t

theorem outer_hook_three {v g K Q : Nat} {p : NativePort v g→Rat} {δ : Rat}
    {extra : (NativePort v g→Bool)→Prop} (choose : OuterKeepHook v g K Q p δ extra)
    {β γ ι : Type} (X : List β) (Y : List γ) (Z : List ι)
    (A : β→List (RangedRead (NativePort v g))) (B : γ→List (RangedRead (NativePort v g)))
    (C : ι→List (RangedRead (NativePort v g)))
    (count : X.length+Y.length+Z.length≤Q^K)
    (xb : ∀ x∈X,VerifiedReadBudget (allNativePorts v g) (A x) Q)
    (yb : ∀ y∈Y,VerifiedReadBudget (allNativePorts v g) (B y) Q)
    (zb : ∀ z∈Z,VerifiedReadBudget (allNativePorts v g) (C z) Q) :
    let U := allNativePorts v g
    ∃ ω∈outcomes U,extra ω ∧ (∀ x∈X,GoodRead U p δ ω (A x)) ∧
      (∀ y∈Y,GoodRead U p δ ω (B y)) ∧ (∀ z∈Z,GoodRead U p δ ω (C z)) := by
  let L := (X.map A ++ Y.map B) ++ Z.map C
  have fit (t : List (RangedRead (NativePort v g))) (m : t∈L) :
      VerifiedReadBudget (allNativePorts v g) t Q := by
    simp only [L,List.mem_append,List.mem_map] at m
    rcases m with (⟨x,m,rfl⟩|⟨y,m,rfl⟩)|⟨z,m,rfl⟩
    · exact xb x m
    · exact yb y m
    · exact zb z m
  obtain ⟨ω,w,e,all⟩ := choose L (by simpa only [L,List.length_append,List.length_map] using count) fit
  refine ⟨ω,w,e,?_,?_,?_⟩
  · exact fun x m => all _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨x,m,rfl⟩)))
  · exact fun y m => all _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨y,m,rfl⟩)))
  · exact fun z m => all _ (List.mem_append_right _ (List.mem_map.mpr ⟨z,m,rfl⟩))

/-- One common protection, merge, and color outcome for the three
native families of tests. In particular the chosen hub counts and
ordinary tuple tags refer to the *same* frozen pin matching. -/
theorem joint_column_rows_with_conditioned {κ : Type} (K : Nat) (δ : Rat) (δ0 : 0<δ) :
    ∀ Q≥matchingSizeCut K δ 1,∀ {v g c : Nat} (H : List (HubPlacement v g))
      (B : NativeBank v g) (_named : B.named (rosterHome H))
      (D : Nat) (_degree : ∀ x,(rosterIncidence H x).length≤D)
      (n d : Nat) (_n0 : 0<n) (s lo e : Rat)
      (_s0 : 0≤s) (_s1 : s≤1) (_lo0 : 0≤lo) (_lo1 : lo≤((1:Rat)/2)*(s-2*s^(d+1)))
      (_e0 : 0≤e) (_gain : 1-e≤((2^n:Nat):Rat)*lo^n)
      (stock : NativePort v g→ColorStock c) (p : NativePort v g→Rat) (_pB : ∀ a,0≤p a∧p a≤1)
      (extra : (NativePort v g→Bool)→Prop) (_outer : OuterKeepHook v g K Q p δ extra)
      (J : List (AtomTupleForecast v g c)) (X : List (NativeHubOffer v g)) (Y : List (BulkColumn v g c))
      (Z : List (MarkedSlotColumn v g c))
      (observers : List κ)
      (extraMiddle : let paint : BulkPaint v g c := ⟨B,n,stock,p⟩
        ∀ keep,extra keep→κ→List (RangedRead (PlanAddress (bulkPlanSize paint keep))))
      (extraLate : let paint : BulkPaint v g c := ⟨B,n,stock,p⟩
        ∀ keep,extra keep→(PlanAddress (bulkPlanSize paint keep)→Bool)→κ→
          List (RangedRead (ColorAddress (NativePort v g) c)))
      (_count : J.length+X.length+(Y.length+Z.length+observers.length)≤Q^K)
      (_extraFit : let paint : BulkPaint v g c := ⟨B,n,stock,p⟩
        ∀ keep (h : extra keep),∀ t∈observers,
          VerifiedReadBudget (planAddresses (bulkPlanSize paint keep) n) (extraMiddle keep h t) Q ∧
          ∀ ω,VerifiedReadBudget (colorTapeAddresses stock (allNativePorts v g)) (extraLate keep h ω t) Q)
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
      (_ZV : let paint : BulkPaint v g c := ⟨B,n,stock,p⟩
        ∀ z∈Z,VerifiedReadBudget (allNativePorts v g) (z.outer paint) Q ∧
        (∀ k,VerifiedReadBudget (planAddresses (bulkPlanSize paint k) n)
          (z.middle paint d k) Q) ∧
        (∀ k ω,VerifiedReadBudget (colorTapeAddresses stock (allNativePorts v g))
          (z.late paint d k ω) Q))
      (_YF : ∀ y∈Y,y.Far (rosterHome H) (4*(n*(d+1))+2))
      (_far : ∀ t∈J,∀ T∈labelTuples v t.free,t.legal T=true→(t.tagsAt T).Pairwise fun u w =>
        ¬PairWithin (hubIncidence (rosterHome H)) (4*(n*(d+1))+2)
          (atomPair (literalPort u.1)) (atomPair (literalPort w.1))),
      ∃ keep∈outcomes (allNativePorts v g),∃ h : extra keep, ∃ ω∈outcomes (planAddresses (B.prepared n keep).colored.length n),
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
            (3*δ+y.cost paint*e)) ∧
        (let paint : BulkPaint v g c := ⟨B,n,stock,p⟩
         ∀ z∈Z,GoodRead (allNativePorts v g) p δ keep (z.outer paint) ∧
          GoodRead (planAddresses (bulkPlanSize paint keep) n) (planProb s) δ ω
            (z.middle paint d keep) ∧
          GoodRead (colorTapeAddresses stock (allNativePorts v g)) (colorTapeProb stock) δ σ
            (z.late paint d keep ω)) ∧
        (∀ t∈observers,
          GoodRead (planAddresses (B.prepared n keep).colored.length n) (planProb s) δ ω
            (extraMiddle keep h t) ∧
          GoodRead (colorTapeAddresses stock (allNativePorts v g)) (colorTapeProb stock) δ σ
            (extraLate keep h ω t)) := by
  intro Q big v g c H B names D degree n d n0 s lo e s0 s1 l0 l1 e0 gain stock p _pB extra outer J X Y Z observers extraMiddle extraLate count extraFit M M0 v0
    cal outerFit mergeFit colorFit hubOuter hubInner YV ZV YF far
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
  let W := Y.map (Sum.inl : BulkColumn v g c→BulkColumn v g c ⊕ MarkedSlotColumn v g c) ++
    Z.map Sum.inr
  let WE := Sum.elim (fun y : BulkColumn v g c => y.early paint)
    (fun z : MarkedSlotColumn v g c => z.outer paint)
  let WM (k : BulkKeep v g) := Sum.elim (fun y : BulkColumn v g c => y.middle paint d k)
    (fun z : MarkedSlotColumn v g c => z.middle paint d k)
  let WC (k : BulkKeep v g) (w : PlanAddress (bulkPlanSize paint k)→Bool) :=
    Sum.elim (fun y : BulkColumn v g c => y.late paint d k w)
      (fun z : MarkedSlotColumn v g c => z.late paint d k w)
  have staticCount : J.length+X.length+W.length≤Q^K := by
    simp only [W,List.length_append,List.length_map]
    omega
  have WFit {w} (m : w∈W) :
      VerifiedReadBudget U (WE w) Q ∧
      (∀ k,VerifiedReadBudget (planAddresses (bulkPlanSize paint k) n) (WM k w) Q) ∧
      (∀ k ω,VerifiedReadBudget (colorTapeAddresses stock U) (WC k ω w) Q) := by
    simp only [W,List.mem_append,List.mem_map] at m
    rcases m with ⟨y,hy,rfl⟩|⟨z,hz,rfl⟩
    · exact YV y hy
    · exact ZV z hz
  have inY {y} (m : y∈Y) : Sum.inl y∈W := List.mem_append_left _ (List.mem_map.mpr ⟨_,m,rfl⟩)
  have inZ {z} (m : z∈Z) : Sum.inr z∈W := List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩)
  obtain ⟨keep,hkeep,ex,oe,he,ey⟩ := outer_hook_three outer J X W OR HR
    WE staticCount OB hubOuter (fun _ m => (WFit m).1)
  let Jextra := W.map (Sum.inl : (BulkColumn v g c⊕MarkedSlotColumn v g c)→_⊕κ) ++ observers.map Sum.inr
  let AM : _⊕κ→List (RangedRead (PlanAddress (bulkPlanSize paint keep))) :=
    Sum.elim (WM keep) (extraMiddle keep ex)
  let AC (w : PlanAddress (bulkPlanSize paint keep)→Bool) :=
    Sum.elim (WC keep w) (extraLate keep ex w)
  have static_in t : Sum.inl t∈Jextra ↔ t∈W := by simp [Jextra]
  have extra_in t : Sum.inr t∈Jextra ↔ t∈observers := by simp [Jextra]
  have extraCount : J.length+X.length+Jextra.length≤Q^K := by
    simpa only [Jextra,W,List.length_append,List.length_map] using count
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
  obtain ⟨ω,hω,me,mh,my⟩ := choose_three_read_banks K δ δ0 Q big L (planProb s) J X Jextra MR HM
    AM
    (plan_addresses_nodup ..) (fun a _ => tagged_law s s0 s1 a.2) extraCount MB HB (by
      intro t m
      cases t with
      | inl t=>exact (WFit ((static_in t).mp m)).2.1 keep
      | inr t=>exact (extraFit keep ex t ((extra_in t).mp m)).1)
  let A := colorTapeAddresses stock U
  let st := fun u => B.portState n d keep u ω
  let CR := fun t : AtomTupleForecast v g c => t.colorRows stock st
  have CB (t : AtomTupleForecast v g c) (m : t∈J) : VerifiedReadBudget A (CR t) Q :=
    read_budget_of_envelope A (CR t) Q _ _ (Rat.mul_nonneg Rat.natCast_nonneg t.range0)
      (t.color_width_bound stock st) (t.color_total_bound stock st U Uod) (colorFit t m)
  have colorCount : J.length+([] : List Unit).length+Jextra.length≤Q^K := by
    simp only [List.length_nil,Nat.add_zero]
    omega
  obtain ⟨σ,hσ,ce,_,cy⟩ := choose_three_read_banks K δ δ0 Q big A (colorTapeProb stock)
    J ([] : List Unit) Jextra CR (fun _ => []) (AC ω)
    (color_tape_addresses_nodup stock U Uod) (fun a _ => color_tape_probability stock a)
      colorCount CB (by simp) (by
        intro t m
        cases t with
        | inl t=>exact (WFit ((static_in t).mp m)).2.2 keep ω
        | inr t=>exact (extraFit keep ex t ((extra_in t).mp m)).2 ω)
  have my' t (m : t∈W) := my (.inl t) ((static_in t).mpr m)
  have cy' t (m : t∈W) := cy (.inl t) ((static_in t).mpr m)
  refine ⟨keep,hkeep,ex,ω,hω,σ,hσ,?_,?_,?_,?_,?_⟩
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
    have yE : GoodRead U p δ keep (y.early paint) := ey (.inl y) (inY m)
    have yM : GoodRead L (planProb s) δ ω (y.middle paint d keep) := my' (.inl y) (inY m)
    have yC : GoodRead A (colorTapeProb stock) δ σ (y.late paint d keep ω) := cy' (.inl y) (inY m)
    exact y.transfer paint d keep home names (YF y m) n0 s lo e δ s0 s1 l0 l1 e0 gain ω σ yE yM yC
  · dsimp only
    intro z m
    exact ⟨ey (.inr z) (inZ m),my' (.inr z) (inZ m),cy' (.inr z) (inZ m)⟩
  · intro t m
    exact ⟨my (.inr t) ((extra_in t).mpr m),cy (.inr t) ((extra_in t).mpr m)⟩

/-- Legacy native marked columns have no additional conditional observers. -/
theorem joint_column_rows_with_marked (K : Nat) (δ : Rat) (δ0 : 0<δ) :
    ∀ Q≥matchingSizeCut K δ 1,∀ {v g c : Nat} (H : List (HubPlacement v g))
      (B : NativeBank v g) (_named : B.named (rosterHome H))
      (D : Nat) (_degree : ∀ x,(rosterIncidence H x).length≤D)
      (n d : Nat) (_n0 : 0<n) (s lo e : Rat)
      (_s0 : 0≤s) (_s1 : s≤1) (_lo0 : 0≤lo) (_lo1 : lo≤((1:Rat)/2)*(s-2*s^(d+1)))
      (_e0 : 0≤e) (_gain : 1-e≤((2^n:Nat):Rat)*lo^n)
      (stock : NativePort v g→ColorStock c) (p : NativePort v g→Rat) (_pB : ∀ a,0≤p a∧p a≤1)
      (extra : (NativePort v g→Bool)→Prop) (_outer : OuterKeepHook v g K Q p δ extra)
      (J : List (AtomTupleForecast v g c)) (X : List (NativeHubOffer v g)) (Y : List (BulkColumn v g c))
      (Z : List (MarkedSlotColumn v g c))
      (_count : J.length+X.length+(Y.length+Z.length)≤Q^K)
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
      (_ZV : let paint : BulkPaint v g c := ⟨B,n,stock,p⟩
        ∀ z∈Z,VerifiedReadBudget (allNativePorts v g) (z.outer paint) Q ∧
        (∀ k,VerifiedReadBudget (planAddresses (bulkPlanSize paint k) n)
          (z.middle paint d k) Q) ∧
        (∀ k ω,VerifiedReadBudget (colorTapeAddresses stock (allNativePorts v g))
          (z.late paint d k ω) Q))
      (_YF : ∀ y∈Y,y.Far (rosterHome H) (4*(n*(d+1))+2))
      (_far : ∀ t∈J,∀ T∈labelTuples v t.free,t.legal T=true→(t.tagsAt T).Pairwise fun u w =>
        ¬PairWithin (hubIncidence (rosterHome H)) (4*(n*(d+1))+2)
          (atomPair (literalPort u.1)) (atomPair (literalPort w.1))),
      ∃ keep∈outcomes (allNativePorts v g),extra keep ∧ ∃ ω∈outcomes (planAddresses (B.prepared n keep).colored.length n),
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
            (3*δ+y.cost paint*e)) ∧
        (let paint : BulkPaint v g c := ⟨B,n,stock,p⟩
         ∀ z∈Z,GoodRead (allNativePorts v g) p δ keep (z.outer paint) ∧
          GoodRead (planAddresses (bulkPlanSize paint keep) n) (planProb s) δ ω
            (z.middle paint d keep) ∧
          GoodRead (colorTapeAddresses stock (allNativePorts v g)) (colorTapeProb stock) δ σ
            (z.late paint d keep ω)) := by
  intro Q big v g c H B names D degree n d n0 s lo e s0 s1 l0 l1 e0 gain stock p law extra outer J X Y Z count M M0 v0
    cal outerFit mergeFit colorFit hubOuter hubInner YV ZV YF far
  obtain ⟨keep,hkeep,ex,w,hw,σ,hσ,hubs,tuples,columns,marked,_⟩ :=
    joint_column_rows_with_conditioned K δ δ0 Q big H B names D degree n d n0 s lo e s0 s1 l0 l1 e0 gain
      stock p law extra outer J X Y Z ([] : List Unit) (fun _ _ _=>[]) (fun _ _ _ _=>[])
      (by simpa only [List.length_nil,Nat.add_zero] using count)
      (by dsimp only; intros k h t m; cases m)
      M M0 v0 cal outerFit mergeFit colorFit hubOuter hubInner YV ZV YF far
  exact ⟨keep,hkeep,ex,w,hw,σ,hσ,hubs,tuples,columns,marked⟩

theorem joint_column_rows_with_outer (K : Nat) (δ : Rat) (δ0 : 0<δ) :
    ∀ Q≥matchingSizeCut K δ 1,∀ {v g c : Nat} (H : List (HubPlacement v g))
      (B : NativeBank v g) (_named : B.named (rosterHome H))
      (D : Nat) (_degree : ∀ x,(rosterIncidence H x).length≤D)
      (n d : Nat) (_n0 : 0<n) (s lo e : Rat)
      (_s0 : 0≤s) (_s1 : s≤1) (_lo0 : 0≤lo) (_lo1 : lo≤((1:Rat)/2)*(s-2*s^(d+1)))
      (_e0 : 0≤e) (_gain : 1-e≤((2^n:Nat):Rat)*lo^n)
      (stock : NativePort v g→ColorStock c) (p : NativePort v g→Rat) (_pB : ∀ a,0≤p a∧p a≤1)
      (extra : (NativePort v g→Bool)→Prop) (_outer : OuterKeepHook v g K Q p δ extra)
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
      ∃ keep∈outcomes (allNativePorts v g),extra keep ∧ ∃ ω∈outcomes (planAddresses (B.prepared n keep).colored.length n),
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
  intro Q big v g c H B names D degree n d n0 s lo e s0 s1 l0 l1 e0 gain stock p law extra outer J X Y count M M0 v0
    cal outerFit mergeFit colorFit hubOuter hubInner YV YF far
  obtain ⟨k,hk,ex,w,hw,σ,hσ,hubs,tuples,columns,_⟩ :=
    joint_column_rows_with_marked K δ δ0 Q big H B names D degree n d n0 s lo e s0 s1 l0 l1 e0 gain
      stock p law extra outer J X Y [] (by simpa only [List.length_nil,Nat.add_zero] using count)
      M M0 v0 cal outerFit mergeFit colorFit hubOuter hubInner YV
      (by dsimp only; intros z h; cases h) YF far
  exact ⟨k,hk,ex,w,hw,σ,hσ,hubs,tuples,columns⟩

end BHPT.AtomPrep.PinMerge
