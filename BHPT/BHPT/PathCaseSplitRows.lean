module
public import BHPT.PathCaseWeightedSplit
public import BHPT.PathCaseMaskTrim

@[expose] public section

/-! Literal reserve weights. Conditional-on-one-resource corrections
are evaluated by deleting that one read, not by conditioning the
success event on its realized color. All jobs, ordinary and reserve,
can be put on this one tape. -/

namespace BHPT.PathCase.WeightedSplit
open BHPT.Coins BHPT.Nibble BHPT.TerminalMoments BHPT.SmallCore

variable {α β ι : Type} [DecidableEq α]

def omitSite (L : List α) (x : Option α) : List α :=
  match x with
  | none => L
  | some a => Hall.without L [a]

theorem omit_subset (L : List α) (x : Option α) : omitSite L x⊆L := by
  intro a h
  cases x
  · exact h
  · exact (Hall.mem_without.mp h).1

theorem omit_nodup (L : List α) (x : Option α) (nd : L.Nodup) : (omitSite L x).Nodup := by
  cases x
  · exact nd
  · exact Hall.without_nodup nd

theorem omit_size (L : List α) (x : Option α) (nd : L.Nodup) :
    (omitSite L x).length≤L.length := (omit_nodup L x nd).length_le_of_subset (omit_subset L x)

theorem omit_one_count (L : List α) (nd : L.Nodup) (x : α) (hx : x∈L) :
    L.length=(omitSite L (some x)).length+1 := by
  have e := Hall.length_without nd (by simp : [x].Nodup) (fun y hy =>
    (List.mem_singleton.mp hy).symm ▸ hx)
  simp only [List.length_cons,List.length_nil,Nat.zero_add] at e
  change L.length=(Hall.without L [x]).length+1
  omega

omit [DecidableEq α] in
theorem takes_color (L : List α) (b : Bool) (ω : α→Bool) :
    takes (L.map fun a => (a,b)) ω=true ↔ ∀ a∈L,ω a=b := by
  simp only [takes,List.all_eq_true,List.mem_map,validBit,beq_iff_eq]
  constructor
  · intro h a ha
    exact (h (a,b) ⟨a,ha,rfl⟩).symm
  · intro h z m
    obtain ⟨a,ha,rfl⟩ := m
    exact (h a ha).symm

theorem omit_score (p : Rat) (b : Bool) (pos : 0<matchingBit p b)
    (L : List α) (nd : L.Nodup) (x : α) (hx : x∈L) (w : Rat) (w0 : 0≤w) (ω : α→Bool) :
    matchingBit p b * (tilt p b L w w0 pos).score ω =
      if ω x=b then (tilt p b (omitSite L (some x)) w w0 pos).score ω else 0 := by
  have e : takes (L.map fun a => (a,b)) ω=true ↔
      ω x=b ∧ takes ((omitSite L (some x)).map fun a => (a,b)) ω=true := by
    simp only [takes_color]
    constructor
    · exact fun h => ⟨h x hx,fun a ha => h a (omit_subset L (some x) ha)⟩
    · intro h a ha
      by_cases y : a=x
      · simpa only [y] using h.1
      · exact h.2 a (Hall.mem_without.mpr ⟨ha,fun m => y (List.mem_singleton.mp m)⟩)
  simp only [TestTerm.score,tilt]
  by_cases z : ω x=b
  · rw [ite_eq_left z]
    have r : takes (L.map fun a => (a,b)) ω =
        takes ((omitSite L (some x)).map fun a => (a,b)) ω := by
      apply Bool.eq_iff_iff.mpr
      simpa only [z,true_and] using e
    rw [r,omit_one_count L nd x hx,Rat.pow_succ]
    by_cases m : takes ((omitSite L (some x)).map fun a => (a,b)) ω
    · simp only [indicator,m,ite_true,Rat.mul_one]
      let c := matchingBit p b
      let d := c^(omitSite L (some x)).length
      have dp := Rat.pow_pos (n:=(omitSite L (some x)).length) pos
      have h := Rat.div_mul_cancel (a:=w) (Rat.ne_of_gt (Rat.mul_pos dp pos))
      have k := Rat.div_mul_cancel (a:=w) (Rat.ne_of_gt dp)
      have ee : ((c*(w/(d*c)))*d)=(w/d)*d := by
        rw [k,show (c*(w/(d*c)))*d=(w/(d*c))*(d*c) by grind,h]
      exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by rw [ee]; exact Rat.le_refl) dp)
        (Rat.le_of_mul_le_mul_right (by rw [ee]; exact Rat.le_refl) dp)
    · simp [indicator,m,Rat.mul_zero]
  · rw [ite_eq_right z]
    have r : takes (L.map fun a => (a,b)) ω=false := by cases h : takes (L.map fun a => (a,b)) ω <;> simp_all
    simp [indicator,r]

structure Row (α β : Type) where
  signs : Bool
  choices : List β
  ignore : Option α

variable (foot : β→List α) (w : β→Rat) (nn : ∀ a,0≤w a)

def terms (p : Rat) (t : Row α β)
    (pos : ∀ b,0<matchingBit p b) : List (TestTerm α) :=
  t.choices.map fun a => tilt p t.signs (omitSite (foot a) t.ignore) (w a) (nn a) (pos _)

theorem mean_row (p : Rat) (t : Row α β) (L : List α)
    (pos : ∀ b,0<matchingBit p b) (nd : L.Nodup)
    (localNd : ∀ a,(foot a).Nodup) (sub : ∀ a,foot a⊆L) :
    expectation (fun _=>p) L (score (terms foot w nn p t pos)) = (t.choices.map w).sum := by
  unfold score terms
  simp only [List.map_map,Function.comp_def]
  rw [expectation_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  exact tilt_mean _ _ _ _ _ _ (pos _) (omit_nodup (foot a) t.ignore (localNd a)) nd
    (fun x h => sub a (omit_subset _ _ h))

/-- The caller pays maximum weighted load and total row mass in the
original fractional law. The inflated point bound is proved directly
on actual retained reads; no length bound on the candidate list. -/
theorem sample_rows (N K r : Nat) (p X Y E ε : Rat)
    (pL : 0≤p ∧ p≤1) (pos : ∀ b,0<matchingBit p b)
    (X0 : 0≤X) (Y0 : 0≤Y) (E0 : 0≤E) (eps : 0<ε)
    (mag : ∀ b r',r'≤r → ((matchingBit p b)^r')⁻¹≤E)
    (large : rawCutoff K ε (exposure (E*X) (E*Y) r)≤N)
    (L : List α) (T : List ι) (test : ι→Row α β)
    (nd : L.Nodup) (ndF : ∀ f,(foot f).Nodup) (sub : ∀ f,foot f⊆L)
    (rank : ∀ f,(foot f).length≤r) (many : T.length≤N^K)
    (total : ∀ t∈T,((test t).choices.map w).sum≤Y)
    (point : ∀ t∈T,∀ a∈L,
      (((test t).choices.filter fun f => decide (a∈omitSite (foot f) (test t).ignore)).map w).sum≤X/(N:Rat)) :
    ∃ ω∈outcomes L,∀ t∈T,
      -ε<score (terms foot w nn p (test t) pos) ω-((test t).choices.map w).sum ∧
      score (terms foot w nn p (test t) pos) ω-((test t).choices.map w).sum<ε := by
  let R (t : ι) := terms foot w nn p (test t) pos
  have amp (t : ι) (a : β) : (tilt p (test t).signs (omitSite (foot a) (test t).ignore)
      (w a) (nn a) (pos _)).weight≤E*w a := by
    change w a * ((matchingBit p (test t).signs)^
      (omitSite (foot a) (test t).ignore).length)⁻¹≤E*w a
    rw [Rat.mul_comm E (w a)]
    exact Rat.mul_le_mul_of_nonneg_left (mag _ _ (Nat.le_trans
      (omit_size _ _ (ndF a)) (rank a))) (nn a)
  have all (t : ι) (ht : t∈T) : ((R t).map TestTerm.weight).sum≤E*Y := by
    have h := Rat.mul_le_mul_of_nonneg_left (total t ht) E0
    unfold R terms
    rw [List.map_map,←rat_sum_map_scale] at *
    exact Rat.le_trans (rat_sum_map_le _ _ _ (fun a _ => amp t a)) h
  have rk (t : ι) (_ht : t∈T) (g : TestTerm α) (h : g∈R t) : g.bits.length≤r := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    change ((omitSite (foot a) (test t).ignore).map (fun x => (x,(test t).signs))).length≤r
    rw [List.length_map]
    exact Nat.le_trans (omit_size _ _ (ndF a)) (rank a)
  have reads (t : ι) (ht : t∈T) (a : α) (ha : a∈L) :
      sensitivity (R t) a≤E*X/(N:Rat) := by
    rw [sensitivity_filter]
    unfold R terms
    rw [List.filter_map,List.map_map]
    have flags (f : β) : ((tilt p (test t).signs (omitSite (foot f) (test t).ignore)
        (w f) (nn f) (pos _)).inspects a) =
        decide (a∈omitSite (foot f) (test t).ignore) := by
      simp [TestTerm.inspects,tilt,List.map_map,Function.comp_def]
    simp only [Function.comp_def,flags]
    refine Rat.le_trans (rat_sum_map_le _ _ _ (fun x _ => amp t x)) ?_
    rw [rat_sum_map_scale]
    have h := Rat.mul_le_mul_of_nonneg_left (point t ht a ha) E0
    simpa only [Rat.div_def,Rat.mul_assoc] using h
  obtain ⟨ω,hw,good⟩ := choose N K r (E*X) (E*Y) ε (Rat.mul_nonneg E0 X0) (Rat.mul_nonneg E0 Y0)
    eps large L (fun _ => p) T R nd (fun _ _ => pL) many rk all reads
  exact ⟨ω,hw,fun t ht => by simpa only [R,mean_row foot w nn p _ _ pos nd ndF sub] using good t ht⟩

end BHPT.PathCase.WeightedSplit
