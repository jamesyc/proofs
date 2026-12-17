module
public import BHPT.PathCaseRawCutoff
public import BHPT.AtomSampleScale

@[expose] public section

/-! One independent split for all actual D+/E paths and resource prices.
The squared read budget uses the maximum *weighted* pair load and the
total weighted path mass, not a bound on the number of whole paths. -/

namespace BHPT.PathCase.WeightedSplit
open BHPT.Coins BHPT.Nibble BHPT.TerminalMoments BHPT.AtomPrep.PinMerge

variable {α : Type} [DecidableEq α]

theorem sensitivity_nonneg (T : List (TestTerm α)) (a : α) : 0≤sensitivity T a := by
  induction T with
  | nil => exact Rat.le_refl
  | cons t T ih =>
    have h : 0≤t.sensitivity a := by
      unfold TestTerm.sensitivity
      split
      · exact t.nonneg
      · exact Rat.le_refl
    exact Rat.add_nonneg h ih

theorem sensitivity_total (L : List α) (nd : L.Nodup) (T : List (TestTerm α))
    (r : Nat) (rank : ∀ t∈T,t.bits.length≤r) :
    (L.map (sensitivity T)).sum≤(r:Rat)*(T.map TestTerm.weight).sum := by
  unfold sensitivity
  rw [rat_sum_map_swap,←rat_sum_map_scale]
  apply rat_sum_map_le
  intro t ht
  have h : (L.map (t.sensitivity)).sum =
      (((L.filter t.inspects).length:Nat):Rat)*t.weight := by
    unfold TestTerm.sensitivity
    have eq (a : α) : (if a∈t.bits.map Prod.fst then t.weight else 0) =
        (if t.inspects a then t.weight else 0) := by
      by_cases y : t.inspects a
      · simp [y,TestTerm.inspects_iff.mp y]
      · have z : a∉t.bits.map Prod.fst := fun r => y (TestTerm.inspects_iff.mpr r)
        simp [y,z]
    simp only [eq,←sum_filter_as_ite,rat_sum_const]
  rw [h]
  exact Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (test_term_read_count L nd t r (rank t ht))) t.nonneg

def exposure (C M : Rat) (r : Nat) := 1+C+C*(r:Rat)*M

/-- Simultaneous bounded-difference estimate for nonnegative weighted
literal tests, including lists with far more assignments than hosts. -/
theorem choose {ι : Type} (N K r : Nat) (C M ε : Rat)
    (C0 : 0≤C) (M0 : 0≤M) (ε0 : 0<ε)
    (big : rawCutoff K ε (exposure C M r)≤N)
    (L : List α) (p : α→Rat) (T : List ι) (W : ι→List (TestTerm α))
    (nd : L.Nodup) (law : ∀ a∈L,0≤p a ∧ p a≤1) (many : T.length≤N^K)
    (rank : ∀ t∈T,∀ w∈W t,w.bits.length≤r)
    (total : ∀ t∈T,((W t).map TestTerm.weight).sum≤M)
    (point : ∀ t∈T,∀ a∈L,sensitivity (W t) a≤C/(N:Rat)) :
    ∃ ω∈outcomes L,∀ t∈T,
      -ε<score (W t) ω-expectation p L (score (W t)) ∧
      score (W t) ω-expectation p L (score (W t))<ε := by
  let A := exposure C M r
  have mn : 0≤C*(r:Rat)*M := Rat.mul_nonneg (Rat.mul_nonneg C0 Rat.natCast_nonneg) M0
  have A0 : 0≤A := by dsimp [A,exposure]; grind
  have den : 0≤(N:Rat)⁻¹ := by
    have lo : 0<N := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) big
    exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr lo))
  have b1 : C/(N:Rat)≤A/(N:Rat) := by
    apply Rat.mul_le_mul_of_nonneg_right _ den
    dsimp [A,exposure]
    grind
  have Cn : 0≤C/(N:Rat) := Rat.mul_nonneg C0 den
  apply chooseRawExplicit K A ε A0 ε0 N big L p T (fun t => score (W t))
    (fun t => sensitivity (W t)) nd law many
  · intro t ht a ha
    exact ⟨score_has_width _ _,Rat.le_trans (point t ht a ha) b1⟩
  · intro t ht
    let d := sensitivity (W t)
    have sum := Rat.le_trans (sensitivity_total L nd (W t) r (rank t ht))
      (Rat.mul_le_mul_of_nonneg_left (total t ht) (Rat.natCast_nonneg (a:=r)))
    have e := rat_sum_map_le L (fun a => p a*d a*d a) (fun a => (C/(N:Rat))*d a) (by
      intro a ha
      have d0 := sensitivity_nonneg (W t) a
      have e0 := Rat.mul_le_mul_of_nonneg_right (law a ha).2 d0
      rw [Rat.one_mul] at e0
      exact Rat.mul_le_mul_of_nonneg_right (Rat.le_trans e0 (point t ht a ha)) d0)
    rw [rat_sum_map_scale] at e
    have final := Rat.mul_le_mul_of_nonneg_left sum Cn
    refine Rat.le_trans e (Rat.le_trans final ?_)
    change C/(N:Rat)*((r:Rat)*M)≤A/(N:Rat)
    have h : C/(N:Rat)*((r:Rat)*M)=C*(r:Rat)*M*(N:Rat)⁻¹ := by
      simp only [Rat.div_def]
      grind
    rw [h]
    apply Rat.mul_le_mul_of_nonneg_right _ den
    dsimp [A,exposure]
    grind

def matchingBit (p : Rat) (b : Bool) : Rat := prescribedWeight p (some b)

def tilt (p : Rat) (b : Bool) (L : List α) (w : Rat) (w0 : 0≤w)
    (pos : 0<matchingBit p b) : TestTerm α where
  bits := L.map fun a => (a,b)
  weight := w/(matchingBit p b)^L.length
  nonneg := Rat.mul_nonneg w0 (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos pos)))

theorem tilt_mean (L R : List α) (p : Rat) (b : Bool)
    (w : Rat) (w0 : 0≤w) (pos : 0<matchingBit p b)
    (nd : L.Nodup) (ndR : R.Nodup) (sub : L⊆R) :
    expectation (fun _ => p) R (tilt p b L w w0 pos).score = w := by
  let T := tilt p b L w w0 pos
  have e : T.bits.map Prod.fst=L := by simp [T,tilt,Function.comp_def]
  change expectation (fun _ => p) R (fun ω => T.weight*indicator (takes T.bits ω))=w
  rw [exp_scale,joint_event (fun _ => p) R T.bits ndR (by rwa [e]) (by rwa [e])]
  have prod (L : List α) : ((L.map fun _ => matchingBit p b).prod)=(matchingBit p b)^L.length := by
    induction L with
    | nil => simp
    | cons a L ih => simp [ih,Rat.pow_succ,Rat.mul_comm]
  have re : (T.bits.map (fun u => prescribedWeight p (some u.2))).prod =
      (matchingBit p b)^L.length := by
    simp only [T,tilt,List.map_map,Function.comp_def]
    exact prod L
  rw [re]
  exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos pos))

end BHPT.PathCase.WeightedSplit
