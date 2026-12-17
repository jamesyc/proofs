module
public import BHPT.PathChestRectangle

@[expose] public section

/-! Linear routing formula for an arbitrary splitting of each
entry among three-walks. For an entry (x,y) allocated to (a,b),
load + on (x,b), + on (a,y), and - on (a,b). Intermediate
endpoints may equal the initial ones: double uses then cancel
algebraically. -/

namespace BHPT.PathCase.Engine.Linear
variable {α β : Type} {L : List α} {M : List β} {r : α → Rat} {c : β → Rat}

abbrev Allocation (α β : Type) := α → β → α → β → Rat

def weave (L : List α) (M : List β) (W : Allocation α β) (x : α) (y : β) :=
  total L (fun a => total M (fun b => W x b a y + W a y x b - W a b x y))

theorem weave_rows (L : List α) (M : List β) (W : Allocation α β) (x : α) :
    total M (weave L M W x) =
      total M (fun b => total L (fun a => total M (W x b a))) := by
  unfold weave
  rw [swap_total M L (fun y a =>
    total M (fun b => W x b a y + W a y x b - W a b x y)),
    swap_total M L (fun b a => total M (W x b a))]
  apply total_eq
  intro a _
  simp only [sub_total,add_total]
  rw [swap_total M M (fun y b => W x b a y),
    swap_total M M (fun y b => W a b x y)]
  grind

theorem weave_cols (L : List α) (M : List β) (W : Allocation α β) (y : β) :
    total L (fun x => weave L M W x y) =
      total L (fun a => total L (fun x => total M (W a y x))) := by
  unfold weave
  simp only [sub_total,add_total]
  rw [swap_total L L (fun x a => total M (W a y x)),
    swap_total L L (fun x a => total M (fun b => W a b x y))]
  grind

theorem weave_margins {f : α → β → Rat} (p : Margins L M r c f) (W : Allocation α β)
    (split : ∀ x ∈ L, ∀ y ∈ M, total L (fun a => total M (W x y a)) = f x y) :
    Margins L M r c (weave L M W) := by
  constructor
  · intro x hx;rw [weave_rows,←p.rows _ hx]
    exact total_eq fun y hy => split x hx y hy
  · intro y hy;rw [weave_cols,←p.cols _ hy]
    exact total_eq fun x hx => split x hx y hy

theorem weave_small {e : Rat} (lp : 0 < mass L) (mp : 0 < mass M)
    (W : Allocation α β)
    (h : ∀ x ∈ L, ∀ y ∈ M, ∀ a ∈ L, ∀ b ∈ M,
      Small e (mass L*mass M*W x y a b)) (x : α) (hx : x ∈ L) (y : β) (hy : y ∈ M) :
    Small (3*e) (weave L M W x y) := by
  apply small_box lp mp
  intro a ha b hb
  have t := ((h x hx b hb a ha y hy).add (h a ha y hy x hx b hb)).sub (h a ha b hb x hx y hy)
  rw [show e+e+e = 3*e by grind] at t
  have e1 (w u v z : Rat) : w*(u+v-z) = w*u + w*v - w*z := by grind
  rw [e1];exact t

theorem weave_legal (G : α → β → Bool) (W : Allocation α β)
    (h : ∀ x ∈ L, ∀ y ∈ M, ∀ a ∈ L, ∀ b ∈ M, W x y a b ≠ 0 →
      G x b = true ∧ G a y = true ∧ G a b = true)
    (x) (hx : x ∈ L) (y) (hy : y ∈ M) (no : G x y ≠ true) :
    weave L M W x y = 0 := by
  apply total_zero
  intro a ha
  apply total_zero
  intro b hb
  have l : W x b a y = 0 := Classical.byContradiction
    (fun h1 => no (h x hx b hb a ha y hy h1).1)
  have r : W a y x b = 0 := Classical.byContradiction
    (fun h1 => no (h a ha y hy x hx b hb h1).2.1)
  have t : W a b x y = 0 := Classical.byContradiction
    (fun h1 => no (h a ha b hb x hx y hy h1).2.2)
  rw [l,r,t];decide +kernel

end BHPT.PathCase.Engine.Linear
