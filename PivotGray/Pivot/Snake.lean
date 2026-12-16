module
public import Pivot.Local.Path

/-!
# Reflected traversal of fibers

Only the two boundary choices must transfer across each edge of the
outer path.  The rest of the fibers may have unrelated vertex sets.
-/
@[expose] public section
namespace Pivot

variable {α β : Type} {S : α → Prop} {T : β → Prop}
         {R : α → α → Prop} {F : β → β → Prop}

private theorem snakeAux (sym : ∀ {x y}, R x y → R y x)
    (key : α → β) (p q : β → α)
    (fiber : ∀ y, T y → Hamilton (fun x => S x ∧ key x = y) R (p y) (q y))
    (across : ∀ u, T u → ∀ v, T v → F u v → R (p u) (p v) ∧ R (q u) (q v))
    (y : β) (ys : List β) (nd : (y :: ys).Nodup) (mem : ∀ z, z ∈ y :: ys → T z)
    (step : Steps F (y :: ys)) :
    ∃ b, Hamilton (fun x => S x ∧ key x ∈ (y :: ys)) R (p y) b := by
  induction ys generalizing y p q with
  | nil =>
    exact ⟨q y, (fiber y (mem y (by simp))).congr (by simp)⟩
  | cons z zs ih =>
    obtain ⟨disjoint, tail⟩ := List.nodup_cons.mp nd
    obtain ⟨b, h⟩ := ih q p
      (fun v hv => (fiber v hv).rev sym)
      (fun u hu v hv huv => (across u hu v hv huv).symm)
      z tail (fun w hw => mem w (List.mem_cons_of_mem _ hw)) step.2
    have hy := mem y (by simp)
    have hz := mem z (by simp)
    have no : ∀ x, S x ∧ key x = y → S x ∧ key x ∈ z :: zs → False := by
      intro x hx kx
      exact disjoint (hx.2 ▸ kx.2)
    have seam := (across y hy z hz step.1).2
    refine ⟨b, ((fiber y hy).join h no seam).congr ?_⟩
    intro x
    simp only [List.mem_cons, and_or_left]

/-- The fiber traversal only prescribes its first endpoint. -/
theorem Hamilton.snake {c d : β} (h : Hamilton T F c d)
    (sym : ∀ {x y}, R x y → R y x)
    (key : α → β) (p q : β → α)
    (outside : ∀ x, S x → T (key x))
    (fiber : ∀ y, T y → Hamilton (fun x => S x ∧ key x = y) R (p y) (q y))
    (across : ∀ u, T u → ∀ v, T v → F u v → R (p u) (p v) ∧ R (q u) (q v)) :
    ∃ b, Hamilton S R (p c) b := by
  obtain ⟨l, nd, mem, steps, first, _⟩ := h
  obtain ⟨ys, rfl⟩ := List.head?_eq_some_iff.mp first
  obtain ⟨b, hb⟩ := snakeAux sym key p q fiber across c ys nd
    (fun x => (mem x).mp) steps
  exact ⟨b, hb.congr (fun x => ⟨And.left, fun hx => ⟨hx, (mem _).mpr (outside x hx)⟩⟩)⟩

end Pivot
