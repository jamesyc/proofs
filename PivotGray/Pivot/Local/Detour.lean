module
public import Pivot.Local.Rails

/-!
# Doubled intervals and a mandatory detour

The embedding is arbitrary: the internal vertices of the detour need not
even have the type of the two-layer vertices. The construction retains the given detour
as a block, without requiring any parity hypothesis.
-/

@[expose] public section
namespace Pivot
variable {α β : Type} {S : α → Prop} {R : α → α → Prop} {u v w : α}

/-- Having crossed the initial rung and used a mandatory detour into
`(w,true)`, the remaining rows can be listed all the way to `(v,true)`. -/
theorem Hamilton.forcedRemainder (h : Hamilton S R u v) (hw : S w)
    (uw : u ≠ w) (wv : w ≠ v) (sym : ∀ {x y}, R x y → R y x) (edge : R w v) :
    Hamilton (fun z : α × Bool => S z.1 ∧ z.1 ≠ u)
      (StripAdj R) (w,true) (v,true) := by
  have uv : u ≠ v := by
    rintro rfl
    exact uw (h.sole w hw).symm
  obtain ⟨y,_,tail⟩ := h.uncons uv
  obtain ⟨_,L,U,left,right,dis,em,_⟩ :=
    tail.cutAfter ⟨hw,Ne.symm uw⟩ wv sym
  have first := (left.rev sym).perimeter sym true
  have last := (right.rev sym).perimeter sym false
  exact (first.join last (fun _ a b => dis _ a b)
    (.inl ⟨edge,rfl⟩)).congr (fun z => em z.1)

def ImageOf (f : α → β) (S : α → Prop) (y : β) : Prop :=
  ∃ x, S x ∧ f x = y

theorem Hamilton.push {Q : β → β → Prop} (h : Hamilton S R u v) (f : α → β)
    (inj : ∀ x, S x → ∀ y, S y → f x = f y → x = y)
    (step : ∀ x, S x → ∀ y, S y → R x y → Q (f x) (f y)) :
    Hamilton (ImageOf f S) Q (f u) (f v) :=
  h.map f inj step (fun _ => Iff.rfl)

/-- The three consecutive intervals are the first rung, the given detour,
and the forced remainder. The detour may be a single vertex. -/
theorem Hamilton.forcedDetour {D : β → Prop} {Q : β → β → Prop} {a b : β}
    (h : Hamilton S R u v) (hw : S w) (uw : u ≠ w) (wv : w ≠ v)
    (sym : ∀ {x y}, R x y → R y x) (edge : R w v)
    (f : α × Bool → β)
    (inj : ∀ x, S x.1 → ∀ y, S y.1 → f x = f y → x = y)
    (step : ∀ x, S x.1 → ∀ y, S y.1 → StripAdj R x y → Q (f x) (f y))
    (detour : Hamilton D Q a b) (away : ∀ x, S x.1 → ¬ D (f x))
    (enter : Q (f (u,true)) a) (leave : Q b (f (w,true))) :
    Hamilton (fun z => ImageOf f (fun t => S t.1) z ∨ D z) Q
      (f (u,false)) (f (v,true)) := by
  have first := (Hamilton.singleton u R).perimeter sym false
  have last := h.forcedRemainder hw uw wv sym edge
  have su := h.ends.1
  have before := first.push f (Q := Q)
    (fun x hx y hy => inj x (hx.symm ▸ su) y (hy.symm ▸ su))
    (fun x hx y hy => step x (hx.symm ▸ su) y (hy.symm ▸ su))
  have after := last.push f (Q := Q)
    (fun x hx y hy => inj x hx.1 y hy.1)
    (fun x hx y hy => step x hx.1 y hy.1)
  have mid := before.join detour
    (by rintro _ ⟨x,hx,rfl⟩ hd; exact away x (hx.symm ▸ su) hd) enter
  refine (mid.join after ?_ leave).congr ?_
  · rintro _ (⟨x,hx,eq⟩ | hd) ⟨y,hy,rfl⟩
    · have e := inj x (hx.symm ▸ su) y hy.1 eq
      exact hy.2 (e ▸ hx)
    · exact away y hy.1 hd
  · intro z
    constructor
    · rintro ((⟨x,hx,e⟩ | hd) | ⟨x,hx,e⟩)
      · exact .inl ⟨x,(hx.symm ▸ su : S x.1),e⟩
      · exact .inr hd
      · exact .inl ⟨x,hx.1,e⟩
    · rintro (⟨x,hx,e⟩ | hd)
      · by_cases t : x.1 = u
        · exact .inl (.inl ⟨x,t,e⟩)
        · exact .inr ⟨x,⟨hx,t⟩,e⟩
      · exact .inl (.inr hd)

end Pivot
