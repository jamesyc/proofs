module
public import Pivot.Chain.Interval
public import Pivot.Local.Optional

/-!
# Splitting off one terminal vertex

The terminal coordinate is represented by its literal label. Its choices
above a row are exactly those preserving validity, not just those inherited
from the bare line.
-/
@[expose] public section
namespace Pivot

variable {k m n : Nat}

theorem Escapes.reroute {ι : Type} {p q : ι → Option ι} {i : ι}
    (agree : ∀ j, j ≠ i → p j = q j) (safe : Escapes q i) {v : ι}
    (h : Escapes p v) : Escapes q v := by
  induction h with
  | @exit j hj =>
    by_cases eq : j = i
    · exact eq.symm ▸ safe
    · exact .exit ((agree j eq).symm.trans hj)
  | @step j t hj _ ih =>
    by_cases eq : j = i
    · exact eq.symm ▸ safe
    · exact .step ((agree j eq).symm.trans hj) ih

namespace Line

/-- Append one literal label. -/
def addLast (x : State k) (a : Nat) : State (k+1) :=
  (interval k 1).paste x (fun _ => a)

@[simp] theorem addLast_low (x : State k) (a : Nat) (i : Fin k) :
    addLast x a (i.castAdd 1) = x i := (interval k 1).paste_lo _ _ _

@[simp] theorem addLast_high (x : State k) (a : Nat) :
    addLast x a (Fin.last k) = a := (interval k 1).paste_hi _ _ 0

theorem addLast_eta (x : State (k+1)) :
    addLast (x ∘ Fin.castAdd 1) (x (Fin.last k)) = x := by
  have e : (fun _ : Fin 1 => x (Fin.last k)) = x ∘ Fin.natAdd k := by
    funext j
    have hj : j = 0 := by omega
    subst j; rfl
  unfold addLast
  rw [e]
  exact (interval k 1).paste_eta x

theorem addLast_inj {x y : State k} {a b : Nat} (h : addLast x a = addLast y b) :
    x = y ∧ a = b := by
  have g := (interval k 1).paste_inj h
  exact ⟨g.1,congrFun g.2 0⟩

theorem addLast_flip {x y : State k} {a b : Nat}
    (h : StripAdj Flip (x,a) (y,b)) : Flip (addLast x a) (addLast y b) := by
  change (Flip x y ∧ a = b) ∨ (x = y ∧ a ≠ b) at h
  rcases h with ⟨h,rfl⟩ | ⟨rfl,ne⟩
  · exact (interval k 1).flip_lo _ h
  · exact (interval k 1).flip_hi _ ⟨0,ne,fun j hj => by omega⟩

variable (G : Line (k+1))

noncomputable def options (x : State k) : List Nat := by
  classical
  exact (G.labels (Fin.last k)).filter (fun a => decide (G.Valid (addLast x a)))

@[simp] theorem mem_options {x : State k} {a : Nat} :
    a ∈ options G x ↔ G.Valid (addLast x a) := by
  classical
  simp only [options,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h => h.2,fun h => ⟨by simpa using h.1 (Fin.last k),h⟩⟩

theorem replaceLast {x : State k} {a b : Nat} (ha : G.Valid (addLast x a))
    (hb : b ∈ G.labels (Fin.last k))
    (safe : Escapes (G.parent (addLast x b)) (Fin.last k)) :
    G.Valid (addLast x b) := by
  have agree : ∀ j, j ≠ Fin.last k → addLast x a j = addLast x b j := by
    intro j hj
    let i : Fin k := ⟨j.val,by have : (Fin.last k).val = k := rfl; omega⟩
    have eq : j = i.castAdd 1 := rfl
    rw [eq,addLast_low,addLast_low]
  refine ⟨?_,fun j => Escapes.reroute (fun t ht => ?_) safe (ha.2 j)⟩
  · intro j
    by_cases hj : j = Fin.last k
    · simpa [hj] using hb
    · rw [← agree j hj]
      exact ha.1 j
  · simp [Net.parent,agree t ht]

theorem replaceLast_exit {x : State k} {a b : Nat} (ha : G.Valid (addLast x a))
    (hb : Exit G (Fin.last k) b) : G.Valid (addLast x b) :=
  replaceLast G ha hb.1 (.exit (by simp [Net.parent,hb.2]))

/-- A full row at a true exit is the ordinary smaller chain. -/
theorem tail_valid {a : Nat} (ha : Exit G (Fin.last k) a) (x : State k) :
    G.Valid (addLast x a) ↔ (G.interior (interval k 1) (fun _ => a)).Valid x := by
  have ex : (G.exterior (interval k 1)).Valid (fun _ => a) := by
    refine ⟨?_,?_⟩
    · intro j
      have hj : j = 0 := by omega
      subst j
      exact ha.1
    · intro j
      have hj : j = 0 := by omega
      subst j
      apply Escapes.exit
      change (interval k 1).outside (G.head (Fin.last k) a) = none
      rw [ha.2]; rfl
  exact (G.pasted_valid _ _ _).trans (and_iff_right ex)

theorem tail_map {S : State k → Prop} {u v : State k} {a b : Nat}
    (p : Hamilton (fun z : State k × Nat => S z.1 ∧ z.2 ∈ options G z.1)
      (StripAdj Flip) (u,a) (v,b))
    (all : ∀ x c, G.Valid (addLast x c) → S x) :
    Hamilton G.Valid Flip (addLast u a) (addLast v b) := by
  refine p.map (fun z => addLast z.1 z.2) ?_ ?_ ?_
  · rintro ⟨x,c⟩ _ ⟨y,d⟩ _ e
    exact Prod.ext (addLast_inj e).1 (addLast_inj e).2
  · rintro ⟨x,c⟩ _ ⟨y,d⟩ _ h
    exact addLast_flip h
  · intro z
    constructor
    · intro hz
      refine ⟨(z ∘ Fin.castAdd 1,z (Fin.last k)),?_,addLast_eta z⟩
      exact ⟨all _ _ (by rw [addLast_eta]; exact hz),
        (mem_options G).mpr (by rw [addLast_eta]; exact hz)⟩
    · rintro ⟨⟨x,c⟩,⟨_,h⟩,rfl⟩
      exact (mem_options G).mp h

end Line
end Pivot
