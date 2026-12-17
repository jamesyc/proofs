module
public import BHPT.PathCaseReserveStars

@[expose] public section

/-! The actual D/E path rows, their one-omitted incidence tests, and
every reserve star are sampled on one independent resource tape. -/
namespace BHPT.PathCase.NativeSplit
open BHPT.AtomPrep BHPT.Binary BHPT.Coins BHPT.Nibble BHPT.SmallCore
  BHPT.PathCase.WeightedSplit

variable {v g j : Nat} {S : Fin j→AtomTemplate v g}

abbrev StarID (v g j : Nat) := RowID v g j ⊕ BulkStar v g

def stars (v g : Nat) : List (BulkStar v g) :=
  (List.finRange g).map .row ++ (List.finRange v).map .column ++ (List.finRange v).map .physical

theorem star_mem (s : BulkStar v g) : s∈stars v g := by
  cases s <;> simp [stars]

def prelistStars (v g j : Nat) : List (StarID v g j) :=
  (prelist v g j).map .inl ++ (stars v g).map .inr

@[simp] theorem prelistStars_length :
    (prelistStars v g j).length=(prelist v g j).length+g+v+v := by
  simp [prelistStars,stars,Nat.add_assoc]

private theorem star_choice_mass (s : BulkStar v g) (h : Rat) :
    (((s.tokens (j:=j)).map fun _ => h/(v:Rat)).sum) =
      ((s.tokens (j:=j)).length:Rat)*(h/(v:Rat)) := rat_sum_const _ _

private theorem star_count_score
    (s : BulkStar v g) (p : Rat) (pos : ∀ b,0<matchingBit p b)
    (V : Nat) (V0 : 0<V) (ω : BulkSite v g j→Bool) :
    let L := s.tokens (j:=j)
    let h := matchingBit p false
    let a := h/(V:Rat)
    (L.map fun x => (tilt p false [x] a
      (Rat.mul_nonneg (Rat.le_of_lt (pos false)) (Rat.le_of_lt (Rat.inv_pos.mpr
        (Rat.natCast_pos.mpr V0)))) (pos false)).score ω).sum=(reserveStarCount ω s:Rat)/(V:Rat) := by
  let L := s.tokens (j:=j)
  let h := matchingBit p false
  have h0 : 0<h := pos false
  have q0 : 0<(V:Rat) := Rat.natCast_pos.mpr V0
  have e : (h/(V:Rat))/(h^1) = (V:Rat)⁻¹ := by
    rw [Rat.pow_one]
    apply Rat.le_antisymm
    · apply Rat.le_of_mul_le_mul_right _ h0
      rw [Rat.div_mul_cancel (Rat.ne_of_gt h0),Rat.div_def,Rat.mul_comm h]
      exact Rat.le_refl
    · apply Rat.le_of_mul_le_mul_right _ h0
      rw [Rat.div_mul_cancel (Rat.ne_of_gt h0),Rat.div_def,Rat.mul_comm h]
      exact Rat.le_refl
  change (L.map fun x => (tilt p false [x] (h/(V:Rat)) _ _).score ω).sum=_
  simp only [tilt,TestTerm.score,List.map_cons,List.map_nil,List.length_cons,List.length_nil,
    Nat.zero_add]
  change (L.map fun x => ((h/(V:Rat))/(h^1))*indicator (takes [(x,false)] ω)).sum=_
  rw [e,rat_sum_map_scale]
  have eq (x : BulkSite v g j) : indicator (takes [(x,false)] ω)=indicator (!ω x) := by
    cases s : ω x <;> simp [takes,validBit,s,indicator]
  simp only [eq]
  unfold indicator
  rw [←sum_filter_as_ite,rat_sum_const,Rat.mul_one,reserveStarCount,List.countP_eq_length_filter,
    Rat.div_def,Rat.mul_comm]

theorem measured_prices_and_stars
    (T : List (AtomChoice S)) (w : Fin T.length→Rat)
    {K c : Nat} {D μ : Rat} (R : BulkPressures T w K c D μ)
    (unit : ∀ a,atomRawMass T a w=1) (h E ε X : Rat)
    (h0 : 0≤h) (h1 : h≤1/2) (p0 : ∀ b,0<matchingBit (1-h) b)
    (E0 : 0≤E) (ε0 : 0<ε) (X0 : 1≤X)
    (Q : Nat) (Qv : Q≤v) (g2 : g≤2*v) (Xlim : 8*R.price≤X/(Q:Rat))
    (amp : ∀ b r,r≤2*K+1 → ((matchingBit (1-h) b)^r)⁻¹≤E)
    (K0 : Nat) (big : rawCutoff K0 ε (exposure (E*X) (E*1) (2*K+1))≤Q)
    (many : (prelistStars v g j).length≤Q^K0) :
    ∃ ω∈outcomes (List.finRange (AtomResourceCount j v g)),
      (∀ a b,Box (atomRawMass (table T ω b) a (rawWeight T w ω (1-h) b)-1) ε) ∧
      (∀ x,(∀ a,x≠jobToken a) → ω x=true →
        Box ((1-h)*rowStock (initial (atomChoiceHypergraph (table T ω true))) x
          (rawWeight T w ω (1-h) true)-baseLoad T w x) ε) ∧
      ∀ s,(reserveStarCount ω s:Rat)≤(2*h+ε)*(v:Rat) := by
  let p : Rat := 1-h
  have bit : matchingBit p false=h := by change (1-(1-h):Rat)=h; grind
  let β := Fin T.length ⊕ BulkSite v g j
  let foot : β→List (BulkSite v g j) := Sum.elim (support T) (fun a => [a])
  let wt : β→Rat := Sum.elim w (fun _ => h/(v:Rat))
  let v0 : 0<(v:Rat) := Rat.natCast_pos.mpr R.order
  let q0 : 0<(Q:Rat) := Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le
    (Nat.pow_pos (by decide)) big)
  have wt0 (a : β) : 0≤wt a := by
    cases a with
    | inl a => exact R.nonnegative a
    | inr a => exact Rat.mul_nonneg h0 (Rat.le_of_lt (Rat.inv_pos.mpr v0))
  let F : StarID v g j→WeightedSplit.Row (BulkSite v g j) β := fun x =>
    match x with
    | .inl r => ⟨(nativeRow T r).signs,(nativeRow T r).choices.map .inl,(nativeRow T r).ignore⟩
    | .inr s => ⟨false,s.tokens.map .inr,none⟩
  have one : (h/(v:Rat))*(v:Rat)=h := Rat.div_mul_cancel (Rat.ne_of_gt v0)
  have hv : 0≤h/(v:Rat) := Rat.mul_nonneg h0 (Rat.le_of_lt (Rat.inv_pos.mpr v0))
  have scale (s : BulkStar v g) : ((s.tokens (j:=j)).length:Rat)*(h/(v:Rat))≤2*h := by
    have e := Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (s.token_limit (j:=j) g2)) hv
    change _≤(2*v:Nat)*(h/(v:Rat)) at e
    rw [Rat.natCast_mul,Rat.natCast_ofNat,show 2*(v:Rat)*(h/(v:Rat))=2*h by grind] at e
    exact e
  have point : h/(v:Rat)≤X/(Q:Rat) := by
    apply Rat.le_of_mul_le_mul_right _ q0
    rw [Rat.div_mul_cancel (Rat.ne_of_gt q0)]
    have e := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr Qv) hv
    rw [one] at e
    exact Rat.le_trans e (Rat.le_trans (by grind : h≤1) X0)
  have base_row (a : RowID v g j) : (((F (.inl a)).choices.map wt).sum) =
      (((nativeRow T a).choices.map w).sum) := by simp [F,wt,List.map_map,Function.comp_def]
  have base_terms (a : RowID v g j) :
      terms foot wt wt0 p (F (.inl a)) p0=terms (support T) w R.nonnegative p (nativeRow T a) p0 := by
    simp only [terms,F,List.map_map,Function.comp_def]
    rfl
  obtain ⟨ω,ho,H⟩ := sample_rows foot wt wt0 Q K0 (2*K+1) p X 1 E ε
    ⟨by dsimp [p]; grind,by dsimp [p]; grind⟩ p0
    (Rat.le_trans (by decide : (0:Rat)≤1) X0) (by decide) E0 ε0 amp big
    (List.finRange _) (prelistStars v g j) F (List.nodup_finRange _)
    (fun a => by cases a with | inl a => exact support_nd T a | inr a => simp [foot])
    (fun _ _ _ => List.mem_finRange _)
    (fun a => by cases a with
      | inl a => exact support_rank T R.rank a
      | inr a => change ([a]:List _).length≤_; simp)
    many (by
      intro a _
      cases a with
      | inl a =>
        rw [base_row]
        cases a with
        | inl a =>
          change atomRawMass T a.1 w≤1
          rw [unit]
          exact Rat.le_refl
        | inr x =>
          rw [nativeRow,mean_retained,baseLoad,←unit_normalization T w unit]
          exact R.degree x
      | inr s =>
        simp only [F,List.map_map,Function.comp_def]
        change ((s.tokens (j:=j)).map fun _ => h/(v:Rat)).sum≤1
        rw [star_choice_mass]
        exact Rat.le_trans (scale s) (by grind)) (by
      intro a _ x _
      cases a with
      | inl a =>
        have h := row_pair_bound T w R unit a x
        simp only [F,List.filter_map,List.map_map,Function.comp_def] at *
        exact Rat.le_trans h Xlim
      | inr s =>
        simp only [F,List.filter_map,List.map_map,Function.comp_def]
        change (((s.tokens (j:=j)).filter fun a => decide (x∈[a])).map fun _ => h/(v:Rat)).sum≤_
        rw [rat_sum_const]
        have e : (((s.tokens (j:=j)).filter fun a => decide (x∈[a])).length)≤1 := by
          apply List.Nodup.length_le_of_subset ((s.tokens_nd (j:=j)).filter _) (l₂:=[x])
          intro a ha
          have a' := List.mem_singleton.mp (of_decide_eq_true (List.mem_filter.mp ha).2)
          exact List.mem_singleton.mpr a'.symm
        exact Rat.le_trans (by
          have w := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr e) hv
          simpa only [Rat.natCast_ofNat,Rat.one_mul] using w) point)
  have rows (a : RowID v g j) : (.inl a : StarID v g j)∈prelistStars v g j :=
    List.mem_append_left _ (List.mem_map.mpr ⟨a,row_mem a,rfl⟩)
  have old (a : RowID v g j) :
      Box (score (terms (support T) w R.nonnegative p (nativeRow T a) p0) ω-
        (((nativeRow T a).choices.map w).sum)) ε := by
    have e := H (.inl a) (rows a)
    rw [base_terms,base_row] at e
    exact ⟨Rat.le_of_lt e.1,Rat.le_of_lt e.2⟩
  refine ⟨ω,ho,?_,?_,?_⟩
  · intro a b
    have e := old (.inl (a,b))
    change Box (score (terms (support T) w R.nonnegative p ⟨b,jobCandidateIDs T a,none⟩ p0) ω-
      atomRawMass T a w) ε at e
    rwa [←raw_job_mass T w R.nonnegative,unit] at e
  · intro x notJob on
    have e := old (.inr x)
    rw [nativeRow,mean_retained] at e
    have p := stock_color T w R.nonnegative ω p true p0 x notJob
    rw [ite_eq_left on] at p
    rw [←p] at e
    exact e
  · intro s
    have e := (H (.inr s) (List.mem_append_right _
      (List.mem_map.mpr ⟨s,star_mem s,rfl⟩))).2
    simp only [F,score,terms,List.map_map,Function.comp_def] at e
    change (s.tokens.map fun x => (tilt p false [x] (h/(v:Rat)) hv (p0 false)).score ω).sum-
      (s.tokens.map fun _ => h/(v:Rat)).sum<ε at e
    have e0 : (s.tokens.map fun x => (tilt p false [x] (h/(v:Rat)) hv (p0 false)).score ω).sum=
         (reserveStarCount ω s:Rat)/(v:Rat) := by
      simpa only [bit] using star_count_score s p p0 v R.order ω
    rw [e0,star_choice_mass] at e
    have u := scale s
    have b : (reserveStarCount ω s:Rat)/(v:Rat)≤2*h+ε := Rat.le_of_lt (by grind)
    have z := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt v0)
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt v0)] at z

end BHPT.PathCase.NativeSplit
