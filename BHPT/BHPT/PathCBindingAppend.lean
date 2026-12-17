module
public import BHPT.PathCMatchedCrops

@[expose] public section

/-! Compose original-crop bindings without changing either catalogue.
Work serials are used only to keep job domains distinct; advertised
crop IDs, positions and physical endpoint labels are preserved. -/
namespace BHPT.PathCase.CPrecharge.Binding
open BHPT.SmallCore

variable {b m : Nat} {Fam : Family m} {BP : (i : Fin m)→BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b}
variable {P Q : List (CWork A)} (left : Binding A P) (right : Binding A Q)

noncomputable def appendOwner (J : CWork A) : CropAddress C := by
  classical
  exact if J∈P then left.owner J else right.owner J

theorem appendOwner_left {J : CWork A} (h : J∈P) :
    appendOwner left right J=left.owner J := by classical simp [appendOwner,h]

theorem appendOwner_right
    (dom : ∀ J∈Q,J∉P) {J : CWork A} (h : J∈Q) :
    appendOwner left right J=right.owner J := by classical simp [appendOwner,dom J h]

noncomputable def append
    (dom : ∀ J∈Q,J∉P)
    (names : ∀ J∈P,∀ K∈Q,left.owner J≠right.owner K) :
    Binding A (P++Q) where
  once := List.nodup_append.mpr ⟨left.once,right.once,fun j hj k hk eq => dom k hk (eq ▸ hj)⟩
  owner := appendOwner left right
  nameless := by
    intro j hj k hk e
    rcases List.mem_append.mp hj with hj|hj <;> rcases List.mem_append.mp hk with hk|hk
    · rw [appendOwner_left left right hj,appendOwner_left left right hk] at e
      exact left.nameless j hj k hk e
    · rw [appendOwner_left left right hj,appendOwner_right left right dom hk] at e
      exact False.elim (names j hj k hk e)
    · rw [appendOwner_right left right dom hj,appendOwner_left left right hk] at e
      exact False.elim (names k hk j hj e.symm)
    · rw [appendOwner_right left right dom hj,appendOwner_right left right dom hk] at e
      exact right.nameless j hj k hk e
  length := by
    intro j h
    rcases List.mem_append.mp h with h|h
    · rw [appendOwner_left left right h]; exact left.length j h
    · rw [appendOwner_right left right dom h]; exact right.length j h
  row := by
    intro j h
    rcases List.mem_append.mp h with h|h
    · rw [appendOwner_left left right h]; exact left.row j h
    · rw [appendOwner_right left right dom h]; exact right.row j h
  left := by
    intro j h
    rcases List.mem_append.mp h with h|h
    · rw [appendOwner_left left right h]; exact left.left j h
    · rw [appendOwner_right left right dom h]; exact right.left j h
  right := by
    intro j h
    rcases List.mem_append.mp h with h|h
    · rw [appendOwner_left left right h]; exact left.right j h
    · rw [appendOwner_right left right dom h]; exact right.right j h
  freeOld := by
    intro j h
    rcases List.mem_append.mp h with h|h
    · rw [appendOwner_left left right h]; exact left.freeOld j h
    · rw [appendOwner_right left right dom h]; exact right.freeOld j h
  fixedOld := by
    intro j h
    rcases List.mem_append.mp h with h|h
    · rw [appendOwner_left left right h]; exact left.fixedOld j h
    · rw [appendOwner_right left right dom h]; exact right.fixedOld j h

end BHPT.PathCase.CPrecharge.Binding
