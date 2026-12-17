module
public import BHPT.NibbleWatchFactory
public import BHPT.BinaryExposureSums

@[expose] public section

namespace BHPT.TerminalMoments

open Coins Nibble

/-- All tests observe a single draw. A width certificate need only exist
for each listed test, without choosing widths for unused indices. -/
theorem sample_of_scale_budget
    {N K : Nat} {z A : Rat} (z0 : 0<z) (N2 : 2≤N)
    (budget : let m := (dyadicScale N K z z0).scale
              m*(A/(N:Rat))≤1/2 ∧ 2*m*m*(A/(N:Rat))≤1/2)
    {α ι : Type} [DecidableEq α] (L : List α) (p : α→Rat) (T : List ι)
    (test : ι→(α→Bool)→Rat)
    (nd : L.Nodup) (law : ∀ a∈L,0≤p a ∧ p a≤1) (size : T.length≤N^K)
    (bound : ∀ t∈T, ∃ d : α→Rat,
      (∀ a∈L,HasWidth (test t) a (d a) ∧ d a≤A/(N:Rat)) ∧
      (L.map fun a => p a*d a*d a).sum≤A/(N:Rat)) :
    ∃ ω∈outcomes L,∀ t∈T, -z<test t ω-expectation p L (test t) ∧
      test t ω-expectation p L (test t)<z := by
  let q := dyadicScale N K z z0
  apply choose_dyadic p L law N K T test (fun _ => z) N2 size
  intro t ht sign
  obtain ⟨d,width,variance⟩ := bound t ht
  have w a (ha : a∈L) : HasWidth (signed sign (test t)) a (d a) := by
    cases sign
    · exact width_negative (width a ha).1
    · exact (width a ha).1
  apply Rat.le_trans _ (dyadic_loss_ok N K z z0)
  apply q.bound p L nd law _ d w
  · intro a ha
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (width a ha).2 q.scale0) budget.1
  · have e :
        (L.map fun a => 2*(q.scale*d a)*(q.scale*d a)*p a).sum =
          2*q.scale*q.scale*(L.map fun a => p a*d a*d a).sum := by
      rw [←rat_sum_map_scale]
      apply congrArg List.sum
      apply List.map_congr_left
      intro a _
      grind
    rw [e]
    have nonneg := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) q.scale0) q.scale0
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left variance nonneg) budget.2

/-- Fixed-accuracy specialization; a shrinking error may instead use a
separate dyadic scale estimate and the same sampling lemma. -/
theorem sample_of_size_ready
    {N K : Nat} {z A : Rat} (A0 : 0≤A) (z0 : 0<z) (ready : SizeReady N K z A)
    {α ι : Type} [DecidableEq α] (L : List α) (p : α→Rat) (T : List ι)
    (test : ι→(α→Bool)→Rat)
    (nd : L.Nodup) (law : ∀ a∈L,0≤p a ∧ p a≤1) (size : T.length≤N^K)
    (bound : ∀ t∈T, ∃ d : α→Rat,
      (∀ a∈L,HasWidth (test t) a (d a) ∧ d a≤A/(N:Rat)) ∧
      (L.map fun a => p a*d a*d a).sum≤A/(N:Rat)) :
    ∃ ω∈outcomes L,∀ t∈T, -z<test t ω-expectation p L (test t) ∧
      test t ω-expectation p L (test t)<z := by
  have N2 : 2≤N := by have q := Nat.log2_le_self N; have b := ready.1; omega
  have scale := dyadic_budget N K z A z0 A0 ready.1 ready.2
  exact sample_of_scale_budget (A := A) (K := K) z0 N2 scale.2.2 L p T test nd law size bound

/-- The simultaneous first-exposure concentration rule for normalized
terminal indicators. A caller must bound the influence and integrated
square-influence of every concrete statistic, even for tests that use
the same coin more than once. The rule chooses one common orientation
and reservation sample. -/
theorem initial_terminal_sample
    (K : Nat) (A z : Rat) (A0 : 0≤A) (z0 : 0<z) :
    ∃ N₀ : Nat, ∀ N≥N₀, ∀ {α ι : Type} [DecidableEq α], ∀ (L : List α) (p : α→Rat) (T : List ι)
      (test : ι→(α→Bool)→Rat) (d : ι→α→Rat),
      L.Nodup → (∀ a∈L,0≤p a ∧ p a≤1) → T.length≤N^K →
      (∀ t∈T,∀ a∈L,HasWidth (test t) a (d t a) ∧ d t a≤A/(N:Rat)) →
      (∀ t∈T,(L.map fun a => p a*d t a*d t a).sum≤A/(N:Rat)) →
      ∃ ω∈outcomes L,∀ t∈T, -z<test t ω-expectation p L (test t) ∧
        test t ω-expectation p L (test t)<z := by
  obtain ⟨n₀,h⟩ := eventually_size_ready K z A
  refine ⟨n₀,?_⟩
  intro N big α ι dEq L p T test d nd law size width variance
  have ready := h N big
  exact sample_of_size_ready A0 z0 ready L p T test nd law size
    (fun t ht => ⟨d t,width t ht,variance t ht⟩)

end BHPT.TerminalMoments

namespace BHPT.Orientation

open Binary Coins Nibble
variable {v : Nat}

def weightedScore (A : List (Arc v)) (f : Arc v→Rat) : Rat := (A.map f).sum

/-- The orientation switches preserve precise local receipt weights.
A rational witness/probability score is not rounded to an integer
before applying the checked per-vertex operation count. -/
theorem Repair.rational_score_stability {A : List (Arc v)} {D : Fin v→Nat} {H F : Nat}
    (R : Repair A D H F) (nd : A.Nodup) (x : Fin v) (f : Arc v→Rat) (w : Rat) (w0 : 0≤w)
    (edit : ∀ e∈A,Box (f e.swap-f e) (if attached x e then w else 0)) :
    Box (weightedScore R.arcs f-weightedScore A f) (w*((H+2*F:Nat):Rat)) := by
  have old := rat_sum_perm (complement_partition nd R.changedOnce R.oldSubset) f
  rw [List.map_append,List.sum_append] at old
  have new : weightedScore R.arcs f=(R.flipped.map fun e => f e.swap).sum+
      ((complement A R.flipped).map f).sum := by
    simp [R.literal,weightedScore,List.map_map,Function.comp_def]
  have eq : weightedScore R.arcs f-weightedScore A f=
      (R.flipped.map fun e => f e.swap-f e).sum := by
    unfold weightedScore at *
    rw [new,← old,rat_sum_map_sub]
    grind
  rw [eq]
  have d := sum_box R.flipped _ _ (fun e he => edit e (R.oldSubset he))
  rw [←sum_filter_as_ite,rat_sum_const] at d
  have cap := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (R.touchBound x)) w0
  change (((R.flipped.filter (attached x)).length:Nat):Rat)*w≤_ at cap
  exact d.weaken (by simpa only [Rat.mul_comm w] using cap)

end BHPT.Orientation
