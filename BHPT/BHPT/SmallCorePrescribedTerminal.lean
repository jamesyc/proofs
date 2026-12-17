module
public import BHPT.SmallCorePrescribedSwitch

@[expose] public section

/-! Exact counts by well-founded descent, or a concrete closed set of
colors with all the overflow on one side and a deficit on the other. -/
namespace BHPT.SmallCore.BipartiteCopies.Prescribed

variable {b p : Nat} {G : BipartiteCopies b b p} {L : Fin b→Fin b→Prop}
variable {C : Paint G L}

theorem Route.snoc {a t : Fin b} {A : List (Fin b)} (R : Route C a t A)
    (v : Fin b) (sw : C.arrow t v) : Route C a v (A++[v]) := by
  induction R with
  | same a => exact .step sw (.same v)
  | step first _ ih => exact .step first (ih sw)

def Paint.reachable (C : Paint G L) (want : Fin b→Nat) (i : Fin b) : Prop :=
  ∃ a A,want a<C.count a ∧ Route C a i A ∧ A.Nodup

theorem Paint.reachable_of_over (want : Fin b→Nat) {i} (over : want i<C.count i) :
    C.reachable want i := ⟨i,[i],over,.same i,by simp⟩

theorem Paint.reachable_closed (want : Fin b→Nat) {i j}
    (reach : C.reachable want i) (adj : C.arrow i j) : C.reachable want j := by
  obtain ⟨a,A,over,route,nd⟩ := reach
  by_cases hj : j∈A
  · obtain ⟨B,r,ne,_⟩ := route.restrict_to nd j hj
    exact ⟨a,B,over,r,ne⟩
  · exact ⟨a,A++[j],over,route.snoc j adj,List.nodup_append.mpr
      ⟨nd,by simp,fun x hx y hy eq => hj ((List.mem_singleton.mp hy) ▸ (eq ▸ hx))⟩⟩

def Paint.deficit (C : Paint G L) (want : Fin b→Nat) : Nat :=
  mass (List.finRange b) (fun i => want i-C.count i)

theorem Paint.total (C : Paint G L) : mass (List.finRange b) C.count=p := by
  unfold Paint.count
  rw [mass_bucket _ (List.nodup_finRange _)]
  rw [List.filter_eq_self.mpr (fun _ _ => decide_eq_true (List.mem_finRange _)),List.length_finRange]

private theorem mass_strict (S : List α) (a d : α→Nat)
    (le : ∀ x∈S,a x≤d x) (i : α) (mem : i∈S) (lt : a i<d i) :
    mass S a<mass S d := by
  induction S with
  | nil => simp at mem
  | cons x S ih =>
    have bound : ∀ y∈S,a y≤d y := fun y hy => le y (List.mem_cons_of_mem _ hy)
    change a x+mass S a<d x+mass S d
    rcases List.mem_cons.mp mem with h | later
    · subst x
      have less := DegreeLedger.sum_map_le S a d bound
      change mass S a≤mass S d at less
      omega
    · have ihlt := ih bound later
      have xle := le x List.mem_cons_self
      omega

theorem Paint.exists_under (C : Paint G L) (want : Fin b→Nat)
    (total : mass (List.finRange b) want=p) (unequal : ∃ i,C.count i≠want i) :
    ∃ i,C.count i<want i := by
  apply Classical.byContradiction
  intro no
  have le (i : Fin b) : want i≤C.count i :=
    Nat.le_of_not_gt (fun hw => no ⟨i,hw⟩)
  obtain ⟨i,neq⟩ := unequal
  have lt : want i<C.count i := by have a := le i; omega
  have bad := mass_strict (List.finRange b) want C.count (fun i _ => le i) i
    (List.mem_finRange _) lt
  rw [total,C.total] at bad
  exact (Nat.lt_irrefl _) bad

theorem Paint.reduce_deficit (C : Paint G L) (want : Fin b→Nat) {t}
    (under : C.count t<want t) (reach : C.reachable want t) :
    ∃ D : Paint G L,D.deficit want<C.deficit want := by
  obtain ⟨a,A,over,r,keys⟩ := reach
  obtain ⟨D,_,_,_,cnt⟩ := r.reverse_perform keys
  have ne : a≠t := by intro eq; subst a; omega
  have suble (i : Fin b) : want i-D.count i≤want i-C.count i := by
    have h := cnt i
    by_cases it : i=t
    · subst i
      simp only [chip,ite_true,ite_eq_right ne.symm] at h
      omega
    · by_cases ia : i=a
      · subst i
        simp only [chip,ite_true,ite_eq_right it] at h
        omega
      · simp only [chip,ite_eq_right it,ite_eq_right ia] at h
        omega
  have h := cnt t
  simp only [chip,ite_true,ite_eq_right ne.symm] at h
  exact ⟨D,mass_strict (List.finRange b) (fun i => want i-D.count i)
    (fun i => want i-C.count i) (fun i _ => suble i) t (List.mem_finRange _) (by omega)⟩

structure ClosedDeficit (C : Paint G L) (want : Fin b→Nat) where
  A : List (Fin b)
  B : List (Fin b)
  partition : (A++B).Perm (List.finRange b)
  overIn : ∀ i,want i<C.count i→i∈A
  notUnder : ∀ i∈A,want i≤C.count i
  closed : ∀ i∈A,∀ j∈B,¬C.arrow i j
  under : ∃ j∈B,C.count j<want j

/-- The only alternative to an exact legal coloring is the paper's
closed overflow set, not failure of a particular recoloring heuristic. -/
theorem Paint.exact_or_closed (C : Paint G L) (want : Fin b→Nat)
    (total : mass (List.finRange b) want=p) :
    (∃ D : Paint G L,∀ i,D.count i=want i) ∨
      (∃ D : Paint G L,Nonempty (ClosedDeficit D want)) := by
  let good (k : Nat) := ∀ J : Paint G L,J.deficit want=k →
    (∃ D : Paint G L,∀ i,D.count i=want i) ∨
      (∃ D : Paint G L,Nonempty (ClosedDeficit D want))
  have descend (k : Nat) : good k := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro J size
      by_cases all : ∀ i,J.count i=want i
      · exact .inl ⟨J,all⟩
      have uneven : ∃ j,J.count j≠want j := by
        apply Classical.byContradiction
        intro no
        exact all (fun j => Classical.byContradiction (fun h => no ⟨j,h⟩))
      obtain ⟨j,jUnder⟩ := J.exists_under want total uneven
      by_cases can : ∃ i,J.count i<want i ∧ J.reachable want i
      · obtain ⟨i,under,reach⟩ := can
        obtain ⟨D,less⟩ := J.reduce_deficit want under reach
        exact ih (D.deficit want) (size ▸ less) D rfl
      · classical
        let A := (List.finRange b).filter (fun i => decide (J.reachable want i))
        let B := (List.finRange b).filter (fun i => !decide (J.reachable want i))
        have am (i) : i∈A↔J.reachable want i := by simp [A]
        have bm (i) : i∈B↔¬J.reachable want i := by simp [B]
        have partition : (A++B).Perm (List.finRange b) :=
          List.filter_append_perm _ _
        exact .inr ⟨J,⟨⟨A,B,partition,
          fun i h => (am i).mpr (J.reachable_of_over want h),
          fun i im => Nat.le_of_not_gt (fun ui => can ⟨i,ui,(am i).mp im⟩),
          fun i im j' jm sw => (bm j').mp jm (J.reachable_closed want ((am i).mp im) sw),
          ⟨j,(bm j).mpr (fun h => can ⟨j,jUnder,h⟩),jUnder⟩⟩⟩⟩
  exact descend (C.deficit want) C rfl

end BHPT.SmallCore.BipartiteCopies.Prescribed
