module
public import BHPT.PathChestMenuTrade

@[expose] public section

/-! Directed walks with fixed endpoints. A closed walk beginning
at the outside X-hub and visiting distinct labels before its return
has the canonical six- or nine-side presentation used by a collar. -/

namespace BHPT.PathCase.Engine
variable {α : Type} {b : Nat}

def span (x y : α) : List α → Stock α
  | [] => [(x,y)]
  | z :: L => (x,z) :: span z y L

theorem span_join (x y z : α) (L M : List α) :
    span x z (L ++ y :: M) = span x y L ++ span y z M := by
  induction L generalizing x with
  | nil => rfl
  | cons a L ih => rw [List.cons_append,span,span,ih,List.cons_append]

theorem span_tails (x y : α) (L : List α) :
    (span x y L).map Prod.fst = x :: L := by
  induction L generalizing x with
  | nil => rfl
  | cons a L ih => rw [span,List.map_cons,ih]

theorem span_heads (x y : α) (L : List α) :
    (span x y L).map Prod.snd = L ++ [y] := by
  induction L generalizing x with
  | nil => rfl
  | cons a L ih => rw [span,List.map_cons,ih,List.cons_append]

theorem span_length (x y : α) (L : List α) : (span x y L).length = L.length+1 := by
  simpa only [List.length_map,List.length_cons] using congrArg List.length (span_tails x y L)

theorem internal_label {x y v : Site b} {L : List (Site b)} (hv : v ∈ L) :
    v.2 ∈ labels (span x y L) := by
  have e : v ∈ (span x y L).map Prod.fst := by rw [span_tails];exact List.mem_cons_of_mem _ hv
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp e
  exact (has_labels he).1

theorem round_step (i : Nat) : roundRole (i+1) = (roundRole i).next := by
  unfold roundRole
  have c : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rw [Nat.add_mod]
  rcases c with e|e|e <;> rw [e] <;> rfl

theorem closed_rim (h : Site b) (L : List (Site b)) (start : h.1 = .x)
    (n : L.length+1 = 6 ∨ L.length+1 = 9)
    (uniq : ((h::L).map Prod.snd).Nodup)
    (valid : Valid (span h h L)) : Rim (span h h L) := by
  let k := L.length+1
  let s (i : Nat) := (h::L)[i]?.getD h
  have read (i : Nat) (hi : i < k) : s i = (h::L)[i]'hi := by
    unfold s
    rw [List.getElem?_eq_getElem hi]; rfl
  have root : s 0 = h := rfl
  have len : (span h h L).length = k := span_length _ _ _
  have head (i : Nat) (hi : i < k) : s ((i+1)%k) = (L++[h])[i]'(by rw [List.length_append];exact hi) := by
    by_cases p : i < L.length
    · have ii : i+1 < k := Nat.succ_lt_succ p
      rw [Nat.mod_eq_of_lt ii,read _ ii,List.getElem_append_left p]
      rfl
    · have e : i = L.length := by unfold k at hi;omega
      subst i
      rw [Nat.mod_self,root,List.getElem_append_right (Nat.le_refl _)]
      simp
  have link (i : Nat) (hi : i < k) :
      (span h h L)[i]'(by omega) = (s i,s ((i+1)%k)) := by
    apply Prod.ext
    · rw [read i hi]
      have e : i < ((span h h L).map Prod.fst).length := by rw [List.length_map];omega
      rw [← List.getElem_map (f := Prod.fst) (h := e)]
      exact getElem_congr (span_tails h h L) rfl e
    · rw [head i hi]
      have e : i < ((span h h L).map Prod.snd).length := by rw [List.length_map];omega
      rw [← List.getElem_map (f := Prod.snd) (h := e)]
      exact getElem_congr (span_heads h h L) rfl e
  refine ⟨k,n,s,?_,?_,?_⟩
  · intro i hi
    induction i with
    | zero => exact start
    | succ i ih =>
      have u := link i (by omega)
      rw [Nat.mod_eq_of_lt hi] at u
      have y := (valid _ (List.getElem_mem (l := span h h L) (n := i) (by omega))).1
      rw [u] at y
      exact y.symm.trans ((congrArg Role.next (ih (by omega))).trans (round_step i).symm)
  · intro i hi j hj eq
    rw [read i hi,read j hj] at eq
    have ei : i < ((h::L).map Prod.snd).length := by rw [List.length_map];exact hi
    have ej : j < ((h::L).map Prod.snd).length := by rw [List.length_map];exact hj
    exact uniq.eq_of_getElem_eq ei ej (by rw [List.getElem_map,List.getElem_map];exact eq)
  · apply List.Perm.of_eq
    rw [circuit,List.map_map]
    apply List.ext_getElem
    · rw [List.length_map,List.length_range,len]
    · intro i hi hj
      rw [List.getElem_map,List.getElem_range,link i (by omega)]
      rfl

end BHPT.PathCase.Engine
