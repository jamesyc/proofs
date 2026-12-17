module
public import BHPT.SmallCoreGreedyTrace

@[expose] public section

/-! Charge each genuinely witnessed greedy insertion to its original
recipient. At a fixed ceiling only the last positive insertion per
recipient can overshoot, even with arbitrary other insertions. -/
namespace BHPT.SmallCore.RegularGreedy
variable {q : Nat}

def covered (L : List (Move q)) (ok : Move q→Bool) (x : Fin q) : Nat :=
  mass (bucket (L.filter ok) Move.host x) Move.weight

def omitted (L : List (Move q)) (ok : Move q→Bool) : Nat :=
  weight (L.filter fun e => !ok e)

theorem covered_cons (e : Move q) (L : List (Move q)) (ok : Move q→Bool) (x : Fin q) :
    covered (e::L) ok x=
      (if ok e=true ∧ e.host=x then e.weight else 0)+covered L ok x := by
  unfold covered
  by_cases marked : ok e=true
  · by_cases same : e.host=x <;> simp [marked,same,bucket,mass]
  · simp [marked,bucket,mass]

theorem covered_bound {S : Fin q→Nat} {L : List (Move q)} (ok : Move q→Bool) (c M : Nat)
    (law : LiveCeiling ok c S L) (small : ∀ e∈L,e.weight≤M) (x : Fin q)
    (pos : 0<covered L ok x) :
    S x≤c ∧ covered L ok x≤c-S x+M := by
  induction L generalizing S with
  | nil => nomatch pos
  | cons e L ih =>
    have w := small e List.mem_cons_self
    have sm e' (mem : e'∈L) := small e' (List.mem_cons_of_mem e mem)
    have step : (ok e=true→S e.host≤c) ∧ LiveCeiling ok c (update S e) L := law
    have grow := update_mono S e x
    by_cases tail : 0<covered L ok x
    · have h := ih step.2 sm tail
      have o : S x≤c := Nat.le_trans grow h.1
      refine ⟨o,?_⟩
      rw [covered_cons]
      by_cases head : ok e=true ∧ e.host=x
      · have hx : x=e.host := head.2.symm
        simp only [update,hx,ite_true] at h
        rw [ite_eq_left head,hx]
        omega
      · rw [ite_eq_right head,Nat.zero_add]
        omega
    · have growHead : ok e=true ∧ e.host=x := by
        by_cases h : ok e=true ∧ e.host=x
        · exact h
        · rw [covered_cons,ite_eq_right h,Nat.zero_add] at pos
          omega
      have v := step.1 growHead.1
      rw [growHead.2] at v
      refine ⟨v,?_⟩
      rw [covered_cons,ite_eq_left growHead]
      omega

theorem mass_split {α : Type} (L : List α) (ok : α→Bool) (w : α→Nat) :
    mass (L.filter ok) w+mass (L.filter fun e => !ok e) w=mass L w := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases h : ok a <;> simp [h,mass] at ih ⊢ <;> omega

theorem covered_mass (L : List (Move q)) (ok : Move q→Bool) :
    mass (List.finRange q) (covered L ok)+omitted L ok=weight L := by
  unfold covered omitted weight
  rw [mass_weighted_bucket _ (List.nodup_finRange _) (L.filter ok) Move.host Move.weight]
  simp only [List.mem_finRange,decide_true]
  have T : (L.filter ok).filter (fun _ => true)=L.filter ok :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  rw [T]
  exact mass_split L ok Move.weight

/-- Exact finite lower-row accounting, before replacing any mass by
the VL numerical constants. -/
theorem min_total_bound {S : Fin q→Nat} {L : List (Move q)}
    (ok : Move q→Bool) (c initialMax M : Nat)
    (ceiling : LiveCeiling ok c S L) (small : ∀ e∈L,e.weight≤M)
    (initial : ∀ x,S x≤initialMax) :
    mass (List.finRange q) S+weight L≤
      q*(max c initialMax+M)+omitted L ok := by
  let B := max c initialMax+M
  have item (x : Fin q) : S x+covered L ok x≤B := by
    have a := initial x
    by_cases hit : 0<covered L ok x
    · have both := covered_bound ok c M ceiling small x hit
      have g : c≤max c initialMax := Nat.le_max_left _ _
      unfold B
      omega
    · have g : initialMax≤max c initialMax := Nat.le_max_right _ _
      unfold B
      omega
  have sum := DegreeLedger.sum_map_le (List.finRange q)
    (fun x => S x+covered L ok x) (fun _ => B) (fun x _ => item x)
  change mass (List.finRange q) _≤mass (List.finRange q) _ at sum
  rw [mass_add,mass_const,List.length_finRange,Nat.mul_comm B] at sum
  have ledger := covered_mass L ok
  exact (by unfold B at sum; omega)

theorem min_final_unmasked {S : Fin q→Nat} {L : List (Move q)}
    (law : Legal S L) (initialMax M D target : Nat)
    (small : ∀ e∈L,e.weight≤M) (initial : ∀ x,S x≤initialMax)
    (qPos : 0<q) (below : initialMax<target)
    (total : q*(target+M)+D≤mass (List.finRange q) S+weight L)
    (obstructed : ∀ x,omitted L (allowedAt x)≤D) :
    ∀ x,target≤final S L x := by
  intro x
  have h := min_total_bound (allowedAt x) (final S L x) initialMax M (direct_ceiling law x) small initial
  have struck := obstructed x
  by_cases belowFinal : target≤final S L x
  · exact belowFinal
  · have a : max (final S L x) initialMax<target := by
      apply Nat.max_lt.mpr
      omega
    have hlt := Nat.mul_lt_mul_of_pos_left (show max (final S L x) initialMax+M<target+M by omega) qPos
    omega

end BHPT.SmallCore.RegularGreedy
