module
public import BHPT.PathCaseRawThinNative

@[expose] public section

/-! Exact outer keep hook for a native joint hub/column/tuple sampler.
The additional witness stores the same keep and the actual thin
coordinates. It is preserved unchanged through later conditionally
chosen native pin and ordinary color outcomes. -/
namespace BHPT.PathCase.RawThin
open BHPT.Coins BHPT.Nibble BHPT.AtomPrep.PinMerge BHPT.TerminalMoments

variable {v g : Nat}

def Extra (L : LeafRoster v g) (excluded : Fin v→Fin v→Bool)
    (Q : List (RawQuery v g)) (ε q : Rat) (s : Fin g→Rat)
    (keep : NativePort v g→Bool) : Prop :=
  ∃ ω∈outcomes (coordinates v g),realKeep ω=keep ∧
    (∀ t∈Q,Box ((t.actual (raw ω):Rat)*(v:Rat)⁻¹-t.forecast q s) ε) ∧
    ∀ x,Box (((ParityRaw.hits L excluded (raw ω) x).length:Rat)*(v:Rat)⁻¹-
      ParityRaw.forecast L excluded q s x) ε

def hookCost (k b : Nat) : Rat := 1+2*(k:Rat)*(b:Rat)

def hookCutoff (K k b : Nat) (ε : Rat) : Nat :=
  max 16 (2^(4*rawCutoff (K+1) ε (hookCost k b)))

/-- The conclusion is definitionally the keep hook with
Q = sampleScale v, keep rate shoreKeep (1−q) (1−ρ), and this Extra.
The exponent increase buys the union with the A1/A2 and parity rows. -/
theorem choose_hook_mixed {ι : Type} (L : LeafRoster v g) (excluded : Fin v→Fin v→Bool)
    (K k b B : Nat) (k2 : 2≤k) (b0 : 0<b) (B0 : 0<B)
    (ε q ρ : Rat) (s : Fin g→Rat) (ε0 : 0<ε) (hq : 0≤q ∧ q≤1) (ρ0 : 0<ρ)
    (ρ1 : ρ≤1) (hs : ∀ i,0≤s i ∧ s i≤ρ)
    (Q : List (RawQuery v g)) (sizes : Q.length+v≤(sampleScale v)^K)
    (ranks : ∀ t∈Q,t.rank≤k) (count : L.count≤b*v) (guests : g≤b*v)
    (P : ∀ x,L.parentCount x≤B) (G : ∀ i,L.guestCount i≤B)
    (read : B≤(sampleScale v)^2) (big : hookCutoff K k b ε≤v) :
    ∀ (H : List (List (RangedRead (NativePort v g)))) (T : List ι)
      (rows : ι→List (RangedRead (Address v g))),
      H.length+T.length≤(sampleScale v)^K →
      (∀ t∈H,VerifiedReadBudget (allNativePorts v g) t (sampleScale v)) →
      (∀ t∈T,VerifiedReadBudget (coordinates v g) (rows t) (sampleScale v)) →
      ∃ ω∈outcomes (coordinates v g),
        (∀ t∈Q,Box ((t.actual (raw ω):Rat)*(v:Rat)⁻¹-t.forecast q s) ε) ∧
        (∀ x,Box (((ParityRaw.hits L excluded (raw ω) x).length:Rat)*(v:Rat)⁻¹-
          ParityRaw.forecast L excluded q s x) ε) ∧
        (∀ t∈H,Box (scoreOf t (realKeep ω)-expectation (keepLaw q ρ) (allNativePorts v g) (scoreOf t)) ε) ∧
        (∀ t∈T,Box (scoreOf (rows t) ω-expectation (probability q ρ s) (coordinates v g)
          (scoreOf (rows t))) ε) := by
  intro H X rows manyNative aux mix
  let U := sampleScale v
  let T := UnifiedRaw.prelist Q
  let W := UnifiedRaw.rows L excluded
  let C := hookCost k b
  let A := rawCutoff (K+1) ε C
  obtain ⟨h16,hcut⟩ := Nat.max_le.mp big
  have v0 : 0<v := by omega
  have u0 : 0<U := sample_scale_pos _
  have u2 : 2≤U := by
    have f := (Nat.le_log2 (Nat.ne_of_gt v0)).mpr (show 2^4≤v from h16)
    change 2≤2^(v.log2/4)
    exact Nat.pow_le_pow_right (by decide : 0<2) (show 1≤v.log2/4 by omega)
  have du : A≤U := by
    change 2^(4*A)≤v at hcut
    have f := (Nat.le_log2 (Nat.ne_of_gt v0)).mpr hcut
    exact Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n:=A)))
      (Nat.pow_le_pow_right (by decide : 0<2) (show A≤v.log2/4 by omega))
  let both := H.map (Sum.inl : List (RangedRead (NativePort v g))→_⊕ι) ++ X.map Sum.inr
  let scoreAux : _⊕ι→(Address v g→Bool)→Rat := Sum.elim (fun t ω=>scoreOf t (realKeep ω)) (fun t=>scoreOf (rows t))
  let widthAux : _⊕ι→Address v g→Rat := Sum.elim nativeWidth (fun t=>addressWidth (rows t))
  have left t : Sum.inl t∈both ↔ t∈H := by simp [both]
  have right t : Sum.inr t∈both ↔ t∈X := by simp [both]
  have stock : T.length+both.length≤U^(K+1) := by
    simp only [both,List.length_append,List.length_map]
    have rr : T.length≤U^K := by
      simpa only [T,UnifiedRaw.prelist,List.length_append,List.length_map,List.length_finRange] using sizes
    change H.length+X.length≤U^K at manyNative
    rw [Nat.pow_succ]
    have r := Nat.mul_le_mul_left (U^K) u2
    omega
  have widths : U^2*U≤v := by
    rw [←Nat.pow_succ]
    exact Nat.le_trans (Nat.pow_le_pow_right u0 (by decide : 3≤4)) (sample_scale_fourth v v0)
  have vk : (v:Rat)*(v:Rat)⁻¹=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  have vInv0 : 0≤(v:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  have uk : (U:Rat)*(U:Rat)⁻¹=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr u0))
  have uInv0 : 0≤(U:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr u0))
  have widthMax : (B:Rat)*(v:Rat)⁻¹≤(U:Rat)⁻¹ := by
    have F := Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.mul_le_mul_right U read) widths)
    rw [Rat.natCast_mul] at F
    have r := Rat.mul_le_mul_of_nonneg_right F (Rat.mul_nonneg vInv0 uInv0)
    have e : (B:Rat)*(U:Rat)*((v:Rat)⁻¹*(U:Rat)⁻¹)=(B:Rat)*(v:Rat)⁻¹ := by
      calc
        _ = (B:Rat)*(v:Rat)⁻¹*((U:Rat)*(U:Rat)⁻¹) := by grind
        _ = _ := by rw [uk,Rat.mul_one]
    rw [e,←Rat.mul_assoc,vk,Rat.one_mul] at r
    exact r
  have wt (t : UnifiedRaw v g) (ht : t∈T) (a : TestTerm (RawAddress v g)) (ha : a∈W t) :=
    UnifiedRaw.rows_quality L excluded k k2 t (fun w h => ranks w
      ((UnifiedRaw.read_mem Q w).mp (h ▸ ht))) a ha
  have rawMax (t : UnifiedRaw v g) (ht : t∈T) (a : RawAddress v g) :
      sensitivity (W t) a≤(U:Rat)⁻¹ := by
    have e := sensitivity_cardinal (W t) a vInv0 (fun w hw => by
      simpa only [Rat.div_def,Rat.one_mul] using (wt t ht w hw).1)
      (UnifiedRaw.rows_read L excluded B B0 P G t a)
    exact Rat.le_trans e widthMax
  have rawTotal (t : UnifiedRaw v g) (ht : t∈T) : ((W t).map TestTerm.weight).sum≤(b:Rat) := by
    have e := rat_sum_map_le (W t) TestTerm.weight (fun _ => (v:Rat)⁻¹)
      (fun a ha => by simpa only [Rat.div_def,Rat.one_mul] using (wt t ht a ha).1)
    rw [rat_sum_const] at e
    have r := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
      (UnifiedRaw.rows_le L excluded b guests count b0 t)) vInv0
    rw [Rat.natCast_mul,Rat.mul_assoc,vk,Rat.mul_one] at r
    exact Rat.le_trans e r
  have C1 : 1≤C := by
    have x : 0≤2*(k:Rat)*(b:Rat) := Rat.mul_nonneg (Rat.mul_nonneg (by decide)
      Rat.natCast_nonneg) Rat.natCast_nonneg
    dsimp [C,hookCost]
    grind
  have sc : 1/(U:Rat)≤C/(U:Rat) := by
    simpa only [Rat.div_def,Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right C1 uInv0
  have vAux (t) (ht : t∈X) := mix t ht
  have squareX (t) (ht : t∈X) :
      ((coordinates v g).map fun a=>probability q ρ s a*addressWidth (rows t) a*
        addressWidth (rows t) a).sum≤1/(U:Rat) := by
    obtain ⟨D,_,dw,_,eng⟩ := vAux t ht
    exact Rat.le_trans (raw_read_squared_credit _ _ _ D
      (fun a _=>(law q ρ s hq ρ0 ρ1 hs a).2) (fun a _=>dw a)) eng
  obtain ⟨ω,ho,meas,record⟩ := choose_with_aux U (K+1) C ε q ρ s
    (Rat.le_trans (by decide) C1) ε0 hq ρ0 ρ1 hs du T both stock W scoreAux
    (fun t => sensitivity (W t)) widthAux (fun t _ a => unified_bits_nd L excluded t a) (by
      intro t ht a
      refine ⟨WeightedSplit.sensitivity_nonneg _ _,score_has_width _ _,Rat.le_trans (rawMax t ht a) ?_⟩
      simpa only [Rat.div_def,Rat.one_mul] using sc) (by
      intro t ht a _
      cases t with
      | inl t =>
        have z := verified_native q ρ s hq ρ0 ρ1 hs U t (aux t ((left t).mp ht))
        exact ⟨native_width _ _,Rat.le_trans (z.1 a) sc⟩
      | inr t =>
        obtain ⟨D,_,dw,hD,_⟩ := vAux t ((right t).mp ht)
        exact ⟨read_score_spread _ _,Rat.le_trans (dw a) (Rat.le_trans hD sc)⟩) (by
        intro t ht
        let d (x : Address v g) := sensitivity (W t) (base x)
        have lt := rat_sum_map_le (coordinates v g) (fun a => probability q ρ s a*d a*d a)
          (fun a => (U:Rat)⁻¹*d a) (by
            intro a _
            have d0 := WeightedSplit.sensitivity_nonneg (W t) (base a)
            have h := Rat.mul_le_mul_of_nonneg_right (law q ρ s hq ρ0 ρ1 hs a).2 d0
            change _ ≤ 1*d a at h
            rw [Rat.one_mul] at h
            exact Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h (rawMax t ht _)) d0)
        rw [rat_sum_map_scale] at lt
        have q0 : 0≤2*(k:Rat) := Rat.mul_nonneg (by decide) Rat.natCast_nonneg
        have wide := Rat.le_trans (width_total (W t) k (fun a m => (wt t ht a m).2))
          (Rat.mul_le_mul_of_nonneg_left (rawTotal t ht) q0)
        refine Rat.le_trans lt (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left wide uInv0) ?_)
        rw [Rat.mul_comm ((U:Rat)⁻¹)]
        apply Rat.mul_le_mul_of_nonneg_right _ uInv0
        dsimp [C,hookCost]
        grind) (by
      intro t ht
      cases t with
      | inl t =>
        have z := verified_native q ρ s hq ρ0 ρ1 hs U t (aux t ((left t).mp ht))
        exact Rat.le_trans z.2 sc
      | inr t =>
        exact Rat.le_trans (squareX t ((right t).mp ht)) sc)
  refine ⟨ω,ho,?_,?_,?_,?_⟩
  · intro t ht
    have e := meas (.read t) ((UnifiedRaw.read_mem Q t).mpr ht)
    simpa only [W,UnifiedRaw.actual_eq,UnifiedRaw.prediction_eq,UnifiedRaw.count,UnifiedRaw.prediction]
      using (show Box _ ε from ⟨Rat.le_of_lt e.1,Rat.le_of_lt e.2⟩)
  · intro x
    have e := meas (.incoming x) (UnifiedRaw.incoming_mem Q x)
    simpa only [W,UnifiedRaw.actual_eq,UnifiedRaw.prediction_eq,UnifiedRaw.count,UnifiedRaw.prediction]
      using (show Box _ ε from ⟨Rat.le_of_lt e.1,Rat.le_of_lt e.2⟩)
  · intro t ht
    have e := record (.inl t) ((left t).mpr ht)
    simp only [scoreAux,Sum.elim_inl,keep_expectation] at e
    exact ⟨Rat.le_of_lt e.1,Rat.le_of_lt e.2⟩
  · intro t ht
    have e := record (.inr t) ((right t).mpr ht)
    exact ⟨Rat.le_of_lt e.1,Rat.le_of_lt e.2⟩

/-- Legacy client, treating the genuine mixed tape as having no extra reads. -/
theorem choose_hook (L : LeafRoster v g) (excluded : Fin v→Fin v→Bool)
    (K k b B : Nat) (k2 : 2≤k) (b0 : 0<b) (B0 : 0<B)
    (ε q ρ : Rat) (s : Fin g→Rat) (ε0 : 0<ε) (hq : 0≤q ∧ q≤1) (ρ0 : 0<ρ)
    (ρ1 : ρ≤1) (hs : ∀ i,0≤s i ∧ s i≤ρ)
    (Q : List (RawQuery v g)) (sizes : Q.length+v≤(sampleScale v)^K)
    (ranks : ∀ t∈Q,t.rank≤k) (count : L.count≤b*v) (guests : g≤b*v)
    (P : ∀ x,L.parentCount x≤B) (G : ∀ i,L.guestCount i≤B)
    (read : B≤(sampleScale v)^2) (big : hookCutoff K k b ε≤v) :
    ∀ (H : List (List (RangedRead (NativePort v g)))), H.length≤(sampleScale v)^K →
      (∀ t∈H,VerifiedReadBudget (allNativePorts v g) t (sampleScale v)) →
      ∃ keep∈outcomes (allNativePorts v g),Extra L excluded Q ε q s keep ∧
        ∀ t∈H,Box (scoreOf t keep-expectation (keepLaw q ρ) (allNativePorts v g) (scoreOf t)) ε := by
  intro H many native
  obtain ⟨ω,o,test,incoming,normal,_⟩ := choose_hook_mixed L excluded K k b B k2 b0 B0 ε q ρ s ε0 hq ρ0 ρ1 hs
    Q sizes ranks count guests P G read big H ([] : List Unit) (fun _=>[]) (by simpa using many) native (by simp)
  exact ⟨realKeep ω,keep_outcome ω,⟨ω,o,rfl,test,incoming⟩,normal⟩

end BHPT.PathCase.RawThin
