module
public import BHPT.AtomColorTape
public import BHPT.AtomOuterSimultaneous

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble
variable {v g c : Nat} {α : Type} [DecidableEq α]

private theorem read_product_unit (A : List (ReadTerm α)) (ω : α→Bool)
    (unit : ∀ t∈A,0≤t.eval ω ∧ t.eval ω≤1) :
    0≤productValue A ω ∧ productValue A ω≤1 := by
  induction A with
  | nil => change (0:Rat)≤1 ∧ (1:Rat)≤1; exact ⟨by decide,Rat.le_refl⟩
  | cons t A ih =>
    have b := unit t (List.mem_cons_self ..)
    have e := ih (fun r hr => unit r (List.mem_cons_of_mem _ hr))
    change 0≤t.eval ω*productValue A ω ∧ t.eval ω*productValue A ω≤1
    have u := TerminalMoments.rat_mul_le_pair b.2 e.2 e.1 (by decide : (0:Rat)≤1)
    rw [Rat.one_mul] at u
    exact ⟨Rat.mul_nonneg b.1 e.1,u⟩

def AtomTupleForecast.tagsAt (J : AtomTupleForecast v g c) (T : List (Fin v)) :
    List (NativePort v g×Fin c) := J.tags.map (fun t => (t.1.port T,t.2))

def AtomTupleForecast.cutScore (J : AtomTupleForecast v g c)
    (tag : NativePort v g×Fin c→ReadTerm α)
    (unit : ∀ t ω,0≤(tag t).eval ω ∧ (tag t).eval ω≤1) (T : List (Fin v)) : RangedRead α where
  addresses := if J.legal T then productReads ((J.tagsAt T).map tag) else []
  eval ω := if J.legal T then J.weight T*productValue ((J.tagsAt T).map tag) ω else 0
  reads := by
    intro ω σ eq
    by_cases h : J.legal T=true
    · simp only [ite_eq_left h]
      exact congrArg (J.weight T*·) (reads_product _ ω σ (fun a ha => eq a (by rwa [ite_eq_left h])))
    · simp only [ite_eq_right h]
  width := if J.legal T then J.range else 0
  width_nonneg := by split <;> first | exact J.range0 | exact Rat.le_refl
  range := by
    intro ω σ
    by_cases h : J.legal T=true
    · simp only [ite_eq_left h]
      let R := (J.tagsAt T).map tag
      have p := read_product_unit R ω (fun t ht => by
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
        exact unit x ω)
      have q := read_product_unit R σ (fun t ht => by
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
        exact unit x σ)
      change J.weight T*productValue R ω≤J.weight T*productValue R σ+J.range
      by_cases n : 0≤J.weight T
      · have a := Rat.mul_nonneg n q.1
        have b := Rat.mul_le_mul_of_nonneg_left p.2 n
        rw [Rat.mul_one] at b
        have c := (J.weightBound T).2
        grind
      · have w0 : 0≤-(J.weight T) := by grind
        have a := Rat.mul_nonneg w0 p.1
        have b := Rat.mul_le_mul_of_nonneg_left q.2 w0
        rw [Rat.mul_one] at b
        have c := (J.weightBound T).1
        grind
    · simp only [ite_eq_right h,Rat.add_zero]
      exact Rat.le_refl

def AtomTupleForecast.cutFamily (J : AtomTupleForecast v g c)
    (tag : NativePort v g×Fin c→ReadTerm α)
    (unit : ∀ t ω,0≤(tag t).eval ω ∧ (tag t).eval ω≤1) : List (RangedRead α) :=
  (labelTuples v J.free).map (J.cutScore tag unit)

theorem AtomTupleForecast.realized_score_mass (J : AtomTupleForecast v g c)
    (tag : NativePort v g×Fin c→ReadTerm α)
    (unit : ∀ t ω,0≤(tag t).eval ω ∧ (tag t).eval ω≤1)
    (ω : α→Bool) :
    scoreOf (J.cutFamily tag unit) ω=(labelTuples v J.free |>.map
      (fun T => if J.legal T then J.weight T*productValue ((J.tagsAt T).map tag) ω else 0)).sum := by
  unfold scoreOf AtomTupleForecast.cutFamily
  rw [List.map_map]
  rfl

theorem finite_color_term_unit (stock : NativePort v g→ColorStock c)
    (st : NativePort v g→VacancyState) (t : NativePort v g×Fin c)
    (ω : ColorAddress (NativePort v g) c→Bool) :
    0≤(colorTapeTag stock st t).eval ω ∧ (colorTapeTag stock st t).eval ω≤1 := by
  change 0≤(stock t.1).finiteTag (st t.1) t.2 (fun a => ω (t.1,a)) ∧
    (stock t.1).finiteTag (st t.1) t.2 (fun a => ω (t.1,a))≤1
  unfold ColorStock.finiteTag indicator
  split <;> exact ⟨by decide,by decide⟩

theorem fiber_color_term_unit (B : NativeBank v g) (n d : Nat) (keep : NativePort v g→Bool)
    (stock : NativePort v g→ColorStock c) (t : NativePort v g×Fin c)
    (ω : PlanAddress (B.prepared n keep).colored.length→Bool) :
    0≤(B.fiberColorRead n d keep t.1 (stock t.1) t.2).eval ω ∧
      (B.fiberColorRead n d keep t.1 (stock t.1) t.2).eval ω≤1 := by
  change 0≤(stock t.1).byState (B.portState n d keep t.1 ω) (some t.2) ∧
    (stock t.1).byState (B.portState n d keep t.1 ω) (some t.2)≤1
  have p := by_state_normalized (stock t.1) (B.portState n d keep t.1 ω)
  have h := one_mem_le_sum _ _ (fun a _ => p.1 a) (color_alphabet_mem (some t.2))
  exact ⟨p.1 _,Rat.le_trans h (by rw [p.2]; exact Rat.le_refl)⟩

def AtomTupleForecast.colorRows (J : AtomTupleForecast v g c)
    (stock : NativePort v g→ColorStock c) (st : NativePort v g→VacancyState) :=
  J.cutFamily (colorTapeTag stock st) (finite_color_term_unit stock st)

noncomputable def AtomTupleForecast.mergeRows (J : AtomTupleForecast v g c)
    (B : NativeBank v g) (n d : Nat) (keep : NativePort v g→Bool) (stock : NativePort v g→ColorStock c) :=
  J.cutFamily (fun t => B.fiberColorRead n d keep t.1 (stock t.1) t.2)
    (fiber_color_term_unit B n d keep stock)

theorem AtomTupleForecast.actual_color_to_merge (J : AtomTupleForecast v g c)
    (B : NativeBank v g) (n d : Nat) (keep : NativePort v g→Bool) (stock : NativePort v g→ColorStock c)
    (U : List (NativePort v g)) (nd : U.Nodup)
    (valid : ∀ T∈labelTuples v J.free,J.legal T=true→∀ t∈J.tagsAt T,t.1∈U)
    (dist : ∀ T∈labelTuples v J.free,J.legal T=true→((J.tagsAt T).map Prod.fst).Nodup)
    (ω : PlanAddress (B.prepared n keep).colored.length→Bool) :
    expectation (colorTapeProb stock) (colorTapeAddresses stock U)
      (scoreOf (J.colorRows stock (fun u => B.portState n d keep u ω)))=
      scoreOf (J.mergeRows B n d keep stock) ω := by
  let st := fun u => B.portState n d keep u ω
  have expand := funext (J.realized_score_mass (colorTapeTag stock st) (finite_color_term_unit stock st))
  change expectation _ _ (scoreOf (J.cutFamily _ _))=scoreOf (J.cutFamily _ _) ω
  rw [expand,expectation_sum,AtomTupleForecast.realized_score_mass]
  apply congrArg List.sum
  apply List.map_congr_left
  intro T hT
  by_cases l : J.legal T=true
  · simp only [ite_eq_left l,exp_scale]
    rw [color_tape_product stock st U nd (J.tagsAt T) (valid T hT l) (dist T hT l)]
    unfold productValue
    rw [List.map_map]
    rfl
  · simp only [ite_eq_right l,exp_const]

/-- Inner conditional forecast of the genuine merged sample, for
all tuples whose ports meet the actual read-separation rule. -/
theorem AtomTupleForecast.merge_to_forecast (J : AtomTupleForecast v g c)
    (B : NativeBank v g) (home : Fin g→Fin v→Prop) (names : B.named home)
    (n d : Nat) (s : Rat) (keep : NativePort v g→Bool) (stock : NativePort v g→ColorStock c)
    (far : ∀ T∈labelTuples v J.free,J.legal T=true→(J.tagsAt T).Pairwise fun u w =>
      ¬PairWithin (hubIncidence home) (4*(n*(d+1))+2)
        (atomPair (literalPort u.1)) (atomPair (literalPort w.1))) :
    expectation (planProb s) (planAddresses (B.prepared n keep).colored.length n)
      (scoreOf (J.mergeRows B n d keep stock))=
      ((labelTuples v J.free).map (fun T => if J.legal T then J.weight T*
        ((J.tagsAt T).map (fun u => B.conditionalColor n d s keep u.1 (stock u.1) u.2)).prod else 0)).sum := by
  have expand := funext (J.realized_score_mass (fun t => B.fiberColorRead n d keep t.1 (stock t.1) t.2)
    (fiber_color_term_unit B n d keep stock))
  unfold AtomTupleForecast.mergeRows
  rw [expand,expectation_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro T hT
  by_cases l : J.legal T=true
  · simp only [ite_eq_left l,exp_scale]
    rw [inner_native_color_product B home names n d s keep stock (J.tagsAt T) (far T hT l)]
  · simp only [ite_eq_right l,exp_const]

end BHPT.AtomPrep.PinMerge
