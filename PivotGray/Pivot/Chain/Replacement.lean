module
public import Pivot.Chain.Bare
public import Pivot.Local.Path

/-!
# Replacement of states along a path

A listing may be expanded by replacing each state by a disjoint subgraph
that is traceable from any vertex, provided every transition lifts at
every point of its source. If one terminal has a singleton fibre, both
global ends can be prescribed. These hypotheses suffice for restoration
of parallel labels by runs.
-/
@[expose] public section
namespace Pivot

namespace Fibre
variable {α β : Type} {S : α → Prop} {R : α → α → Prop}
  {Q : β → β → Prop} {F : α → β → Prop}

/-- Local data for expanding the vertices of a Hamilton path. -/
structure Expansion (S : α → Prop) (R : α → α → Prop)
    (F : α → β → Prop) (Q : β → β → Prop) : Prop where
  unique : ∀ i, S i → ∀ j, S j → ∀ x, F i x → F j x → i = j
  row : ∀ i, S i → ∀ x, F i x → ∃ y, F i y ∧ Hamilton (F i) Q x y
  next : ∀ i, S i → ∀ j, S j → R i j → ∀ x, F i x → ∃ y, F j y ∧ Q x y

private theorem list_expand (e : Expansion S R F Q) (xs : List α)
    (hn : xs.Nodup) (hm : ∀ i, i ∈ xs → S i) (hc : Steps R xs)
    {a b : α} (hf : xs.head? = some a) (hl : xs.getLast? = some b)
    {x : β} (hx : F a x) :
    ∃ y, F b y ∧ Hamilton (fun z => ∃ i, i ∈ xs ∧ F i z) Q x y := by
  induction xs generalizing a x with
  | nil => simp at hf
  | cons i xs ih =>
    have hi : i = a := Option.some.inj hf
    subst a
    have si := hm i (by simp)
    obtain ⟨u,hu,pi⟩ := e.row i si x hx
    cases xs with
    | nil =>
      have hi : i = b := Option.some.inj hl
      subst b
      exact ⟨u,hu,pi.congr (fun z => by simp)⟩
    | cons j ys =>
      obtain ⟨ni,nd⟩ := List.nodup_cons.mp hn
      have sm : ∀ k, k ∈ j::ys → S k := fun k hk => hm k (List.mem_cons_of_mem _ hk)
      obtain ⟨v,hv,uv⟩ := e.next i si j (sm _ (by simp)) hc.1 u hu
      obtain ⟨w,hw,pj⟩ := ih nd sm hc.2 (a := j) rfl (by simpa using hl) hv
      have disj : ∀ z, F i z → (∃ k, k ∈ j::ys ∧ F k z) → False := by
        rintro z hz ⟨k,hk,hkz⟩
        have ie := e.unique i si k (sm k hk) z hz hkz
        exact ni (ie.symm ▸ hk)
      refine ⟨w,hw,(pi.join pj disj uv).congr ?_⟩
      intro z
      constructor
      · rintro (h | ⟨k,hk,hkz⟩)
        · exact ⟨i, by simp, h⟩
        · exact ⟨k, List.mem_cons_of_mem _ hk, hkz⟩
      · rintro ⟨k,hk,hkz⟩
        rcases List.mem_cons.mp hk with he | hm'
        · subst k
          exact .inl hkz
        · exact .inr ⟨k,hm',hkz⟩

/-- Lift a path starting at any specified point in the initial fibre. -/
theorem Expansion.lift (e : Expansion S R F Q) {a b : α} (h : Hamilton S R a b)
    {x : β} (hx : F a x) :
    ∃ y, F b y ∧ Hamilton (fun z => ∃ i, S i ∧ F i z) Q x y := by
  obtain ⟨xs,nd,mem,st,hd,tl⟩ := h
  obtain ⟨y,hy,p⟩ := list_expand e xs nd (fun i h => (mem i).mp h) st hd tl hx
  exact ⟨y,hy,p.congr (fun z => by simp only [mem])⟩

/-- If an end has a singleton fibre the lift can preserve both endpoints. -/
theorem Expansion.ends (e : Expansion S R F Q) {a b : α} (h : Hamilton S R a b)
    (rs : ∀ {i j}, R i j → R j i) (qs : ∀ {u v}, Q u v → Q v u)
    {x y : β} (hx : F a x) (hy : F b y)
    (one : (∀ z, F a z → z = x) ∨ (∀ z, F b z → z = y)) :
    Hamilton (fun z => ∃ i, S i ∧ F i z) Q x y := by
  rcases one with first | last
  · obtain ⟨z,hz,p⟩ := e.lift (h.rev rs) hy
    rw [first z hz] at p
    exact p.rev qs
  · obtain ⟨z,hz,p⟩ := e.lift h hx
    rw [last z hz] at p
    exact p

end Fibre
end Pivot
