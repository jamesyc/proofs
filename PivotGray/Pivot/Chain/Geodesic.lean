module
public import Pivot.Chain.JumpBase

/-! # Geodesics in the graph of parent assignments

To move toward a prescribed valid assignment, correct a differing
coordinate nearest its root in the target. The trajectory above that
coordinate already agrees with the target. In particular, a coordinate
common to the two ends need never change.
-/
@[expose] public section
namespace Pivot.Line
open Chain
variable {n : Nat} (G : Line n)

theorem valid_change {x : State n} (hx : G.Valid x) {i a} (ma : a ∈ G.labels i)
    (safe : Escapes (G.parent (set x i a)) i) : G.Valid (set x i a) := by
  refine ⟨fun j => ?_,fun j => Escapes.reroute (fun t ht => ?_) safe (hx.2 j)⟩
  · by_cases e : j = i
    · subst j; rw [set_self]; exact ma
    · rw [set_other _ e]; exact hx.1 j
  · rw [Net.parent,Net.parent,set_other _ ht]

theorem change_exit {x : State n} (hx : G.Valid x) {i a} (ex : Exit G i a) :
    G.Valid (set x i a) :=
  valid_change G hx ex.1 (.exit (by rw [Net.parent,set_self,ex.2]))

theorem set_eq {x y : State n} {i : Fin n} (same : ∀ j, j ≠ i → x j = y j) :
    set x i (y i) = y := by
  funext j
  by_cases e : j = i
  · subst j; exact set_self _ _ _
  · exact (set_other _ e _).trans (same _ e)

theorem set_flip {x y : State n} {i : Fin n} (edge : Flip x y)
    (eq : x i = y i) (a : Nat) : Flip (set x i a) (set y i a) := by
  obtain ⟨j,ne,away⟩ := edge
  have ji : j ≠ i := by intro e; subst j; contradiction
  refine ⟨j,by rw [set_other _ ji,set_other _ ji]; exact ne,?_⟩
  intro t tj
  by_cases ti : t = i
  · subst t; rw [set_self,set_self]
  · rw [set_other _ ti,set_other _ ti,away _ tj]

private theorem correction {x y : State n} (hx : G.Valid x) (hy : G.Valid y)
    (ne : x ≠ y) :
    ∃ i, x i ≠ y i ∧ G.Valid (set x i (y i)) := by
  apply Classical.byContradiction
  intro bad
  have agrees : ∀ i, Escapes (G.parent y) i →
      x i = y i ∧ ∀ z : State n, (∀ j, x j = y j → z j = y j) → Escapes (G.parent z) i := by
    intro i esc
    induction esc with
    | @exit i last =>
      have safe : ∀ z : State n, z i = y i → Escapes (G.parent z) i :=
        fun z e => .exit (by rw [Net.parent,e]; exact last)
      have eq : x i = y i := Classical.byContradiction fun h =>
        bad ⟨i,h,valid_change G hx (hy.1 i) (safe _ (set_self _ _ _))⟩
      exact ⟨eq,fun z agree => safe z (agree i eq)⟩
    | @step i j step _ ih =>
      have safe : ∀ z : State n, z i = y i → (∀ t, x t = y t → z t = y t) →
          Escapes (G.parent z) i :=
        fun z e same => .step (by rw [Net.parent,e]; exact step) (ih.2 z same)
      have eq : x i = y i := by
        apply Classical.byContradiction
        intro h
        refine bad ⟨i,h,valid_change G hx (hy.1 i) (safe _ (set_self _ _ _) ?_)⟩
        intro t et
        rw [set_other _ (show t ≠ i by intro e; subst t; contradiction),et]
      exact ⟨eq,fun z agree => safe z (agree i eq) agree⟩
  exact ne (funext fun i => (agrees i (hy.2 i)).1)

theorem geodesic {x y : State n} (hx : G.Valid x) (hy : G.Valid y) :
    ∃ W, (∀ z, W z → G.Valid z ∧ ∀ i, x i = y i → z i = y i) ∧ Hamilton W Flip x y := by
  suffices ∀ d (L : List (Fin n)), L.length ≤ d → (∀ i, x i ≠ y i → i ∈ L) →
      ∃ W, (∀ z, W z → G.Valid z ∧ ∀ i, x i = y i → z i = y i) ∧ Hamilton W Flip x y from
    this _ (List.finRange n) (Nat.le_refl _) (fun i _ => List.mem_finRange i)
  intro d
  induction d generalizing x with
  | zero =>
    intro L len cover
    have eq : x = y := by
      funext i
      exact Classical.byContradiction fun h => by
        have := List.length_pos_of_mem (cover i h)
        omega
    subst x
    exact ⟨_,by rintro _ rfl; exact ⟨hy,fun _ _ => rfl⟩,Hamilton.singleton y Flip⟩
  | succ d ih =>
    intro L len cover
    by_cases eq : x = y
    · subst x
      exact ⟨_,by rintro _ rfl; exact ⟨hy,fun _ _ => rfl⟩,Hamilton.singleton y Flip⟩
    obtain ⟨i,ne,ok⟩ := correction G hx hy eq
    let w := set x i (y i)
    have len' : (L.erase i).length ≤ d := by
      rw [List.length_erase_of_mem (cover i ne)]; omega
    have cov : ∀ j, w j ≠ y j → j ∈ L.erase i := by
      intro j hj
      have ji : j ≠ i := fun h => by subst j; exact hj (set_self _ _ _)
      exact (List.mem_erase_of_ne ji).mpr (cover j (by rw [← set_other x ji (y i)]; exact hj))
    obtain ⟨W,sub,path⟩ := ih ok _ len' cov
    have ds : ∀ z, z = x → W z → False := by
      rintro _ rfl hz
      exact ne ((sub _ hz).2 i (set_self _ _ _))
    have edge : Flip x w :=
      ⟨i,by rw [show w i = y i from set_self _ _ _]; exact ne,
        fun j hj => (set_other _ hj _).symm⟩
    refine ⟨_,?_,(Hamilton.singleton x Flip).join path ds edge⟩
    rintro z (rfl | hz)
    · exact ⟨hx,fun j h => h⟩
    · refine ⟨(sub z hz).1,fun j hj => (sub z hz).2 j ?_⟩
      have ji : j ≠ i := by intro e; subst j; contradiction
      rw [set_other _ ji,hj]

end Pivot.Line
