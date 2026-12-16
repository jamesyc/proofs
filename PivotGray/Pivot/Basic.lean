module
public import Std

/-! # Hamilton listings and functional digraphs

The listings below enumerate predicates, not lists with a possibly
presentation-dependent repetition of labels.  A flip is a literal change
in one coordinate.  No decidability of the ambient relation is required.
-/

@[expose] public section
namespace Pivot

/-- Every pair of consecutive entries satisfies the given relation. -/
def Steps {α : Type} (adj : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: xs => adj a b ∧ Steps adj (b :: xs)

/-- A Hamilton listing with distinguished, possibly equal, ends. -/
def Hamilton {α : Type} (S : α → Prop) (adj : α → α → Prop) (u v : α) : Prop :=
  ∃ xs : List α, xs.Nodup ∧ (∀ x, x ∈ xs ↔ S x) ∧ Steps adj xs ∧
    xs.head? = some u ∧ xs.getLast? = some v

/-- Exactly one coordinate changes. -/
def Flip {ι α : Type} (f g : ι → α) : Prop :=
  ∃ i, f i ≠ g i ∧ ∀ j, j ≠ i → f j = g j

/-- Following parent choices from the specified vertex reaches a sink. -/
inductive Escapes {ι : Type} (p : ι → Option ι) : ι → Prop where
  | exit {i} : p i = none → Escapes p i
  | step {i j} : p i = some j → Escapes p j → Escapes p i

theorem Flip.symm {ι α : Type} {f g : ι → α} (h : Flip f g) : Flip g f := by
  obtain ⟨i, ne, eq⟩ := h
  exact ⟨i, Ne.symm ne, fun j hj => (eq j hj).symm⟩

theorem Flip.ne {ι α : Type} {f g : ι → α} (h : Flip f g) : f ≠ g := by
  obtain ⟨i, ne, _⟩ := h
  exact fun e => ne (congrFun e i)

namespace Hamilton

variable {α β : Type} {S T : α → Prop} {R : α → α → Prop} {a b : α}

theorem singleton (a : α) (R : α → α → Prop) : Hamilton (fun x => x = a) R a a :=
  ⟨[a], by simp, by simp, by simp [Steps], rfl, rfl⟩

theorem congr (h : Hamilton S R a b) (eq : ∀ x, S x ↔ T x) : Hamilton T R a b := by
  obtain ⟨l, nd, mem, rest⟩ := h
  exact ⟨l, nd, fun x => (mem x).trans (eq x), rest⟩

private theorem extendSteps {l : List α} {y : α} (h : Steps R l)
    (last : ∀ x, l.getLast? = some x → R x y) : Steps R (l ++ [y]) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    cases l with
    | nil => exact ⟨last x rfl, trivial⟩
    | cons z l => exact ⟨h.1, ih h.2 (fun w hw => last w (by simpa using hw))⟩

private theorem reverseSteps {l : List α} (h : Steps R l)
    (sym : ∀ {x y}, R x y → R y x) : Steps R l.reverse := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [List.reverse_cons]
    cases l with
    | nil => trivial
    | cons z l =>
      refine extendSteps (ih h.2) ?_
      intro w hw
      have eq : z = w := by simpa using hw
      subst w
      exact sym h.1

theorem rev (h : Hamilton S R a b) (sym : ∀ {x y}, R x y → R y x) :
    Hamilton S R b a := by
  obtain ⟨l, nd, mem, chain, hd, last⟩ := h
  exact ⟨l.reverse, (List.reverse_perm l).symm.nodup nd, fun x => by simpa using mem x,
    reverseSteps chain sym, by simpa, by simpa⟩

private theorem mapSteps {Q : β → β → Prop} (f : α → β)
    (step : ∀ x, S x → ∀ y, S y → R x y → Q (f x) (f y))
    {l : List α} (h : Steps R l) (all : ∀ x, x ∈ l → S x) :
    Steps Q (l.map f) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    cases l with
    | nil => trivial
    | cons y l =>
      exact ⟨step x (all _ (by simp)) y (all _ (by simp)) h.1,
        ih h.2 (fun w hw => all w (List.mem_cons_of_mem _ hw))⟩

private theorem mapNodup (f : α → β)
    (inj : ∀ x, S x → ∀ y, S y → f x = f y → x = y)
    {l : List α} (h : l.Nodup) (all : ∀ x, x ∈ l → S x) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hm, nd⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih nd (fun w hw => all w (List.mem_cons_of_mem _ hw))⟩
    intro bad
    obtain ⟨y, hy, eq⟩ := List.mem_map.mp bad
    have eq' := inj y (all _ (List.mem_cons_of_mem _ hy)) x (all _ (by simp)) eq
    exact hm (eq' ▸ hy)

theorem map {Q : β → β → Prop} {U : β → Prop} (h : Hamilton S R a b) (f : α → β)
    (inj : ∀ x, S x → ∀ y, S y → f x = f y → x = y)
    (step : ∀ x, S x → ∀ y, S y → R x y → Q (f x) (f y))
    (onto : ∀ y, U y ↔ ∃ x, S x ∧ f x = y) :
    Hamilton U Q (f a) (f b) := by
  obtain ⟨l, nd, mem, chain, hd, last⟩ := h
  have all : ∀ x, x ∈ l → S x := fun x => (mem x).mp
  refine ⟨l.map f, mapNodup f inj nd all, ?_, mapSteps f step chain all, ?_, ?_⟩
  · intro y
    rw [onto, List.mem_map]
    simp only [mem]
  · simp [List.head?_map, hd]
  · simp [List.getLast?_map, last]

end Hamilton
end Pivot
