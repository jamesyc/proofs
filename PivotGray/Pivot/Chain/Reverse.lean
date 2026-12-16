module
public import Pivot.Chain.Interval

/-! # Reflection of a labelled line -/
@[expose] public section
namespace Pivot.Line

variable {n : Nat} (G : Line n) {l r : State n}

/-- Reflect the line without renumbering labels at any given vertex. -/
def mirror : Line n where
  labels i := G.labels i.rev
  head i a := (G.head i.rev a).map Fin.rev

def reflect (x : State n) : State n := x ∘ Fin.rev

@[simp] theorem reflect_twice (x : State n) : reflect (reflect x) = x := by
  funext i; simp [reflect]

@[simp] theorem mirror_twice : mirror (mirror G) = G := by
  cases G
  simp [mirror,Option.map_map,Function.comp_def]

theorem flip_reflect {x y : State n} (h : Flip x y) : Flip (reflect x) (reflect y) := by
  obtain ⟨i,ne,eq⟩ := h
  refine ⟨i.rev, by simpa [reflect], fun j hj => eq _ ?_⟩
  intro e
  apply hj
  simpa using congrArg Fin.rev e

theorem mirror_valid {x : State n} (h : G.Valid x) : (mirror G).Valid (reflect x) := by
  have aux : ∀ j, Escapes (G.parent x) j → Escapes ((mirror G).parent (reflect x)) j.rev := by
    intro j hj
    induction hj with
    | exit e =>
      apply Escapes.exit
      simp [Net.parent,mirror,reflect,show G.head _ _ = none from e]
    | @step j t e _ ih =>
      apply Escapes.step (j := t.rev) _ ih
      simp [Net.parent,mirror,reflect,show G.head _ _ = some t from e]
  exact ⟨fun i => h.1 i.rev,fun i => by simpa using aux i.rev (h.2 i.rev)⟩

theorem mirror_path {x y : State n} (p : Hamilton (mirror G).Valid Flip x y) :
    Hamilton G.Valid Flip (reflect x) (reflect y) := by
  apply p.map reflect
  · intro a _ b _ e; simpa using congrArg reflect e
  · exact fun _ _ _ _ => flip_reflect
  · intro z
    constructor
    · intro hz; exact ⟨_,mirror_valid G hz,reflect_twice z⟩
    · rintro ⟨w,hw,rfl⟩; simpa using mirror_valid (mirror G) hw

theorem reverse_right (i : Fin n) : (rightHead i.rev).map Fin.rev = leftHead i := by
  simp only [rightHead,leftHead,Fin.val_rev]
  split <;> split <;> simp [Fin.ext_iff,Fin.val_rev] <;> omega

theorem reverse_left (i : Fin n) : (leftHead i.rev).map Fin.rev = rightHead i := by
  simp only [rightHead,leftHead,Fin.val_rev]
  split <;> split <;> simp [Fin.ext_iff,Fin.val_rev] <;> omega

theorem mirror_left (hr : Right G r) : Left (mirror G) (reflect r) := by
  intro i
  exact ⟨(hr _).1, by simp [mirror,reflect,(hr _).2,reverse_right]⟩

theorem mirror_right (hl : Left G l) : Right (mirror G) (reflect l) := by
  intro i
  exact ⟨(hl _).1, by simp [mirror,reflect,(hl _).2,reverse_left]⟩

theorem mirror_forward (hl : Backward G l) : Forward (mirror G) (reflect l) := by
  intro i hi
  have h := hl i.rev (by simp [Fin.val_rev]; omega)
  exact ⟨h.1, by simp [mirror,reflect,h.2,reverse_left]⟩

/-- A path starting at the prescribed right end, when the available left
steps need not include a left exit. -/
theorem reverseA (h : A n) (hl : Backward G l) (hr : Right G r) :
    ∃ w, Hamilton G.Valid Flip r w := by
  obtain ⟨w,hw⟩ := h (mirror G) _ _ (mirror_left G hr) (mirror_forward G hl)
  exact ⟨reflect w, by simpa using mirror_path G hw⟩

end Pivot.Line
