module
public import BHPT.PinColorSwitch

@[expose] public section

namespace BHPT.AtomPrep.PinColor

variable {l r k : Nat}

def degree (E : List (Line l r)) (v : Port l r) : Nat :=
  (E.filter (fun e => decide (touch v e))).length

def tones (E : List (Ink l r k)) (v : Port l r) : List (Fin k) :=
  (E.filter (fun e => decide (touch v e.1))).map Prod.snd

theorem tones_length (E : List (Ink l r k)) (v : Port l r) :
    (tones E v).length=degree (E.map Prod.fst) v := by
  simp only [tones,degree,List.length_map,List.filter_map,Function.comp_def]

theorem absent_of_missing {E : List (Ink l r k)} {v : Port l r} {a : Fin k}
    (h : a∉tones E v) : absent E v a := by
  intro x hx xV h'
  apply h
  exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,decide_eq_true xV⟩,h'⟩

theorem exists_missing (A : List (Fin k)) (lt : A.length<k) : ∃ a,a∉A := by
  apply Classical.byContradiction
  intro no
  have S : List.finRange k ⊆ A := by
    intro a _
    apply Classical.byContradiction
    exact fun h => no ⟨a,h⟩
  have L := List.Nodup.length_le_of_subset (List.nodup_finRange _) S
  simp only [List.length_finRange] at L
  omega

theorem missing_at (E : List (Ink l r k)) (v : Port l r)
    (lt : degree (E.map Prod.fst) v<k) : ∃ a,absent E v a := by
  obtain ⟨a,ha⟩ := exists_missing (tones E v) (by rw [tones_length]; exact lt)
  exact ⟨a,absent_of_missing ha⟩

theorem degree_cons (E : List (Line l r)) (e : Line l r) (v : Port l r) :
    degree (e::E) v=degree E v+if touch v e then 1 else 0 := by
  by_cases h : touch v e <;> simp [degree,h]

theorem recolor_fst (E : List (Ink l r k)) (a b : Fin k) (x : Fin l) :
    (E.map (recolor E a b x)).map Prod.fst=E.map Prod.fst := by
  rw [List.map_map]
  rfl

/-- Every finite bipartite multigraph of maximum degree at most k
has a proper k-coloring. The output preserves the exact ordered list of
physical copies, allowing repeated entries but no two equal-colored
copies at either port. -/
theorem bipartite_coloring (E : List (Line l r))
    (bound : ∀ v,degree E v≤k) :
    ∃ C : List (Ink l r k),C.map Prod.fst=E ∧ Good C := by
  induction E with
  | nil => exact ⟨[],rfl,List.Pairwise.nil⟩
  | cons e E ih =>
    obtain ⟨C,ec,H⟩ := ih (fun v => by
      have h := bound v
      rw [degree_cons] at h
      by_cases b : touch v e <;> simp [b] at h <;> omega)
    have l := bound (left e)
    have r := bound (right e)
    rw [degree_cons,ite_eq_left (left_touch e)] at l
    rw [degree_cons,ite_eq_left (right_touch e)] at r
    obtain ⟨a,none⟩ := missing_at C (left e) (by rw [ec]; omega)
    obtain ⟨b,none'⟩ := missing_at C (right e) (by rw [ec]; omega)
    let D := C.map (recolor C a b e.1)
    have orig : D.map Prod.fst=E := (recolor_fst C a b e.1).trans ec
    refine ⟨(e,b)::D,by simp only [List.map_cons,orig],List.pairwise_cons.mpr ⟨?_,recolor_good H none⟩⟩
    intro f hf v hv fv neq
    rcases hv with rfl|rfl
    · exact recolor_frees_left none f hf fv neq.symm
    · exact recolor_frees_right H none none' f hf fv neq.symm

def colorClass (E : List (Ink l r k)) (c : Fin k) : List (Line l r) :=
  (E.filter (fun e => decide (e.2=c))).map Prod.fst

theorem class_matching {E : List (Ink l r k)} (H : Good E) (c : Fin k) :
    (colorClass E c).Pairwise (fun e f => ∀ v,touch v e→¬touch v f) := by
  unfold colorClass
  apply List.pairwise_map.mpr
  have h := H.sublist (List.filter_sublist (p := fun e => decide (e.2=c)))
  apply h.imp_of_mem
  intro e f he hf old v x y
  have a := of_decide_eq_true (List.mem_filter.mp he).2
  have b := of_decide_eq_true (List.mem_filter.mp hf).2
  exact old v x y (a.trans b.symm)

end BHPT.AtomPrep.PinColor
