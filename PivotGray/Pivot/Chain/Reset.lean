module
public import Pivot.Chain.Tail

/-!
# Monotone correction to the left

Reset the first coordinates in increasing order. A reset makes the
changed trajectory lead directly into the already corrected interval,
so no cycle is created even when the last choice is kept fixed.
-/
@[expose] public section
namespace Pivot

variable {k n : Nat}

theorem Steps.cons_of_head {α : Type} {R : α → α → Prop} {x y : α} {xs : List α}
    (h : Steps R xs) (e : R x y) (f : xs.head? = some y) : Steps R (x :: xs) := by
  cases xs with
  | nil => contradiction
  | cons z zs =>
    simp at f
    subst z
    exact ⟨e,h⟩

namespace Line

theorem partial_left (G : Line n) {l x : State n} (hl : Left G l)
    {d : Nat} (eq : ∀ i, i.val < d → x i = l i) (j : Fin n) (hj : j.val < d) :
    Escapes (G.parent x) j := by
  induction d generalizing j with
  | zero => omega
  | succ d ih =>
    by_cases hp : 0 < j.val
    · let i : Fin n := ⟨j.val - 1,by omega⟩
      exact Escapes.step (j := i) (by simp [Net.parent,eq j hj,(hl j).2,leftHead,hp,i])
        (ih (fun t ht => eq t (by omega)) i (by simp only [i]; omega))
    · exact Escapes.exit (by simp [Net.parent,eq j hj,(hl j).2,leftHead,hp])

variable (G : Line (k+1)) {l : State (k+1)}

theorem reset_one (hl : Left G l) (x : State k) (a : Nat) (i : Fin k)
    (hp : G.Valid (addLast x a))
    (eq : ∀ j : Fin k, j.val < i.val → x j = l (j.castAdd 1)) :
    G.Valid (addLast (Chain.set x i (l (i.castAdd 1))) a) := by
  let y := Chain.set x i (l (i.castAdd 1))
  have agree : ∀ j, j ≠ i.castAdd 1 → addLast x a j = addLast y a j := by
    intro j hj
    cases j using Fin.addCases with
    | left j =>
      have hji : j ≠ i := fun h => hj (congrArg (Fin.castAdd 1) h)
      simp [y,Chain.set,hji]
    | right j =>
      have he : j = 0 := by omega
      subst j
      change addLast x a (Fin.last k) = addLast y a (Fin.last k)
      simp
  have safe : Escapes (G.parent (addLast y a)) (i.castAdd 1) := by
    apply partial_left G hl (d := i.val+1) _ _ (by simp)
    intro j hj
    let t : Fin k := ⟨j.val,by omega⟩
    have he : j = t.castAdd 1 := rfl
    rw [he,addLast_low]
    by_cases e : t = i
    · rw [e]; exact Chain.set_self _ _ _
    · rw [show y t = x t by exact Chain.set_other x e _]
      exact eq t (by have : t.val = j.val := rfl; omega)
  refine ⟨?_,fun j => Escapes.reroute (fun t ht => ?_) safe (hp.2 j)⟩
  · intro j
    by_cases hji : j = i.castAdd 1
    · rw [hji,addLast_low,Chain.set_self]
      exact (hl _).1
    · rw [← agree j hji]
      exact hp.1 j
  · simp only [Net.parent,agree t ht]

/-- Every fixed option is connected to its copy over the all-left row. -/
theorem reset_walk (hl : Left G l) (x : State k) (a : Nat)
    (hp : G.Valid (addLast x a)) :
    ∃ ys, Steps Flip ys ∧ ys.head? = some x ∧ ys.getLast? = some (l ∘ Fin.castAdd 1) ∧
      ∀ y ∈ ys, G.Valid (addLast y a) := by
  suffices ∀ d t : Nat, d + t = k → ∀ z : State k, G.Valid (addLast z a) →
      (∀ j : Fin k, j.val < t → z j = l (j.castAdd 1)) →
      ∃ ys, Steps Flip ys ∧ ys.head? = some z ∧ ys.getLast? = some (l ∘ Fin.castAdd 1) ∧
        ∀ y ∈ ys, G.Valid (addLast y a) from this k 0 rfl x hp (by intro j; omega)
  intro d
  induction d with
  | zero =>
    intro t ht z hz he
    have e : z = l ∘ Fin.castAdd 1 := funext fun i => he i (by omega)
    exact ⟨[z],trivial,rfl,by rw [e]; rfl,by simpa using hz⟩
  | succ d ih =>
    intro t ht z hz he
    let i : Fin k := ⟨t,by omega⟩
    by_cases changed : z i = l (i.castAdd 1)
    · apply ih (t+1) (by omega) z hz
      intro j hj
      by_cases h : j = i
      · exact h.symm ▸ changed
      · exact he j (by have : i.val = t := rfl; omega)
    · let z' := Chain.set z i (l (i.castAdd 1))
      have hz' := reset_one G hl z a i hz he
      have he' : ∀ j : Fin k, j.val < t + 1 → z' j = l (j.castAdd 1) := by
        intro j hj
        by_cases h : j = i
        · subst j; exact Chain.set_self _ _ _
        · rw [show z' j = z j by exact Chain.set_other z h _]
          exact he j (by have : i.val = t := rfl; omega)
      obtain ⟨ys,hs,hd,tl,sub⟩ := ih (t+1) (by omega) z' hz' he'
      have hstep : Flip z z' := ⟨i,by simpa [z'] using changed,
        fun j hj => (Chain.set_other z hj _).symm⟩
      refine ⟨z :: ys,hs.cons_of_head hstep hd,rfl,?_,?_⟩
      · cases ys with
        | nil => contradiction
        | cons w ws => simpa using tl
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | h
        · exact hz
        · exact sub _ h

end Line
end Pivot
