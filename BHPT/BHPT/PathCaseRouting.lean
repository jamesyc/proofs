module
public import BHPT.PathCaseRunCompose

@[expose] public section

/-! Greedy exact-length routing in the actual residual graph. The
candidate stock for each interior can differ. No independence of the
successive choices is postulated. -/

namespace BHPT.PathCase

open Graph

variable {v : Nat}

/-- The named vertices eligible for a two-edge link in a given mask.
Both physical edges are tested in the actual graph. -/
noncomputable def commonCandidates (G : Graph v) (A : List (Fin v)) (x y : Fin v) :
    List (Fin v) := by
  classical
  exact (List.finRange v).filter fun z => decide (z ∈ A ∧ G.Adj x z ∧ G.Adj z y)

theorem mem_commonCandidates (G : Graph v) (A : List (Fin v)) (x y z : Fin v) :
    z ∈ commonCandidates G A x y ↔ z ∈ A ∧ G.Adj x z ∧ G.Adj z y := by
  classical
  simp [commonCandidates]

theorem commonCandidates_nodup (G : Graph v) (A : List (Fin v)) (x y : Fin v) :
    (commonCandidates G A x y).Nodup := by
  classical
  exact (List.nodup_finRange v).filter _

theorem exists_mem_outside {α : Type} {L W : List α} (d : L.Nodup) (h : W.length < L.length) :
    ∃ x ∈ L, x ∉ W := by
  classical
  by_cases yes : ∃ x ∈ L, x ∉ W
  · exact yes
  · exact False.elim ((Nat.not_le_of_gt h) (d.length_le_of_subset fun x hx =>
      Classical.byContradiction fun no => yes ⟨x,hx,no⟩))

/-- The tail before its last vertex realizes the masks in their
specified order. -/
def matchesMasks : List (List (Fin v)) → List (Fin v) → Prop
  | [], xs => xs.length = 1
  | A::As, x::xs => x ∈ A ∧ matchesMasks As xs
  | _::_, [] => False

abbrev Matches (xs : List (Fin v)) (M : List (List (Fin v))) : Prop := matchesMasks M xs

/-- An actual simple route. At a recursive call all earlier vertices
are barred; the newly chosen vertex has a certified final edge to the
target, so the length-one base case consumes a real edge. -/
theorem route_of_common (G : Graph v) (b : Fin v)
    (masks : List (List (Fin v))) (blocked : List (Fin v)) (a : Fin v)
    (a0 : a ∉ blocked) (b0 : b ∉ blocked) (ab : a ≠ b)
    (direct : masks = [] → G.Adj a b)
    (large : ∀ A ∈ masks, ∀ x ≠ b,
      blocked.length + masks.length + 1 < (commonCandidates G A x b).length) :
    ∃ p : G.Path a b, p.tail.length = masks.length+1 ∧
      (∀ x ∈ a::p.tail, x ∉ blocked) ∧ Matches p.tail masks := by
  induction masks generalizing a blocked with
  | nil =>
    let p : G.Path a b := ⟨[b],⟨direct rfl, trivial⟩,rfl,by simp [ab]⟩
    refine ⟨p,rfl,?_,rfl⟩
    intro x hx
    simp only [p,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact a0
    · exact b0
  | cons A As ih =>
    have l := large A (by simp) a ab
    have l' : (a::b::blocked).length < (commonCandidates G A a b).length := by
      simp only [List.length_cons] at l ⊢
      omega
    obtain ⟨w, wi, wf⟩ := exists_mem_outside (commonCandidates_nodup G A a b) l'
    have W := (mem_commonCandidates G A a b w).mp wi
    have wa : w ∉ a::blocked := by
      intro hw
      rcases List.mem_cons.mp hw with eq | hw
      · exact wf (List.mem_cons.mpr (.inl eq))
      · exact wf (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
    have wb : w ≠ b := fun eq => wf (by simp [eq])
    have bA : b ∉ a::blocked := by simp [Ne.symm ab,b0]
    obtain ⟨p,pl,pf,pm⟩ := ih (a::blocked) w wa bA wb (fun _ => W.2.2)
      (fun M Mh x xb => by
        have q := large M (List.mem_cons_of_mem _ Mh) x xb
        simp only [List.length_cons] at q ⊢
        omega)
    have f : a ∉ w::p.tail := fun ha => pf a ha (by simp)
    refine ⟨p.prepend W.2.1 f, by simp [Graph.Path.prepend,pl], ?_, ?_⟩
    ·
      intro x hx
      change x ∈ a::w::p.tail at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact a0
      · intro h
        exact pf x hx (List.mem_cons_of_mem _ h)
    · exact show w ∈ A ∧ Matches p.tail As from ⟨W.1,pm⟩

namespace Run

/-- Convert a fitted finite simple path to the native indexed run. -/
def ofPath {G : Graph v} {x y : Fin v} (P : G.Path x y) (k : Nat)
    (length : P.tail.length = k) : Run G k where
  site i := (x::P.tail).get ⟨i.val, by simp [length]⟩
  inj := by
    intro p q e
    apply Fin.ext
    exact (List.Nodup.getElem_inj P.distinct).mp e
  walk i := by
    exact Graph.adjacentAlong_of_walk G P.isWalk i.val (by simp [length])

@[simp] theorem ofPath_start {G : Graph v} {x y : Fin v} (P : G.Path x y) (k : Nat)
    (length : P.tail.length = k) : (ofPath P k length).site 0 = x := rfl

theorem ofPath_finish {G : Graph v} {x y : Fin v} (P : G.Path x y) (k : Nat)
    (length : P.tail.length = k) : (ofPath P k length).site (Fin.last k) = y := by
  have h := P.endpoint
  have E : (x::P.tail) ≠ [] := by simp
  rw [List.getLast?_eq_some_getLast E] at h
  have r := Option.some.inj h
  rw [List.getLast_eq_getElem] at r
  simpa [ofPath,length] using r

theorem ofPath_mem {G : Graph v} {x y : Fin v} (P : G.Path x y) (k : Nat)
    (length : P.tail.length = k) (i : Fin (k+1)) : (ofPath P k length).site i ∈ x::P.tail :=
  List.get_mem ..

end Run
end BHPT.PathCase
