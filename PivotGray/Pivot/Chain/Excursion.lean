module
public import Pivot.Chain.Splice
public import Pivot.Chain.Runs
public import Pivot.Local.Cut

/-!
# The two excursions

A pair of parallel paths, joined at their ends to a third path,
can be spliced on the defective side. A run of cliques can be
substituted for a single edge of a host. Neither operation modifies
the endpoints of the main listing.
-/
@[expose] public section
namespace Pivot
namespace Detour
variable {V W Y : Type} {S T U : V → Prop} {R : V → V → Prop}
    {a b c d : V}

/-- Matching cuts of two paths. Only the second path is used to
carry the excursion; when needed the first may also stand alone. -/
def Twin (S T : V → Prop) (R : V → V → Prop) (a b c d : V) : Prop :=
  ∃ p q x y, Marked S R a b p q ∧ Marked T R c d x y ∧ R p x ∧ R y q

theorem Twin.main (h : Twin S T R a b c d) : Hamilton S R a b := by
  obtain ⟨_,_,_,_,s,_,_,_⟩ := h
  exact s.path

theorem Twin.side (h : Twin S T R a b c d) : Hamilton T R c d := by
  obtain ⟨_,_,_,_,_,t,_,_⟩ := h
  exact t.path

/-- The second path and its guest form a cycle. Cut it at the
matching edge and substitute for the edge on the first path. -/
theorem Twin.absorb (h : Twin S T R a b c d) (sym : ∀ {x y}, R x y → R y x)
    (k : Link U R c d) (st : ∀ z, S z → T z → False)
    (su : ∀ z, S z → U z → False) (tu : ∀ z, T z → U z → False) :
    Hamilton (fun z => S z ∨ T z ∨ U z) R a b := by
  obtain ⟨p,q,x,y,s,t,px,yq⟩ := h
  obtain ⟨u,v,hp,du,vc⟩ := k.rev sym
  have loop := (t.joinRight hp tu du).rotate vc
  exact s.splice (loop.rev sym)
    (fun z sz e => e.elim (st z sz) (su z sz)) px yq

/-- Map a cut and both its adjacent pieces through an embedding. -/
theorem imageMark {F : W → Prop} {Q : W → W → Prop} {u v p q : W}
    (m : Marked F Q u v p q) (f : W → V)
    (inj : ∀ x, F x → ∀ y, F y → f x = f y → x = y)
    (map : ∀ x, F x → ∀ y, F y → Q x y → R (f x) (f y))
    (onto : ∀ z, S z ↔ ∃ x, F x ∧ f x = z) :
    Marked S R (f u) (f v) (f p) (f q) := by
  obtain ⟨L,H,l,h,disj,mem,e⟩ := m
  have subL : ∀ x, L x → F x := fun x hx => (mem x).mp (.inl hx)
  have subH : ∀ x, H x → F x := fun x hx => (mem x).mp (.inr hx)
  let A := fun z => ∃ x, L x ∧ f x = z
  let B := fun z => ∃ x, H x ∧ f x = z
  refine ⟨A,B,l.map f
    (fun x hx y hy => inj x (subL x hx) y (subL y hy))
    (fun x hx y hy => map x (subL x hx) y (subL y hy)) (fun _ => Iff.rfl),
    h.map f (fun x hx y hy => inj x (subH x hx) y (subH y hy))
    (fun x hx y hy => map x (subH x hx) y (subH y hy)) (fun _ => Iff.rfl),
    ?_,?_,map p (subL _ l.ends.2) q (subH _ h.ends.1) e⟩
  · rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact disj x hx ((inj y (subH y hy) x (subL x hx) eq) ▸ hy)
  · intro z
    simp only [A,B,onto,← mem,or_and_right,exists_or]

theorem Twin.ofCopies {F : W → Prop} {Q : W → W → Prop} {u v : W}
    (h : Hamilton F Q u v) (ne : u ≠ v) (f g : W → V)
    (fi : ∀ x, F x → ∀ y, F y → f x = f y → x = y)
    (gi : ∀ x, F x → ∀ y, F y → g x = g y → x = y)
    (fm : ∀ x, F x → ∀ y, F y → Q x y → R (f x) (f y))
    (gm : ∀ x, F x → ∀ y, F y → Q x y → R (g x) (g y))
    (fs : ∀ z, S z ↔ ∃ x, F x ∧ f x = z)
    (gt : ∀ z, T z ↔ ∃ x, F x ∧ g x = z)
    (pair : ∀ x, F x → R (f x) (g x)) (sym : ∀ {x y}, R x y → R y x) :
    Twin S T R (f u) (f v) (g u) (g v) := by
  obtain ⟨w,e,tail⟩ := h.uncons ne
  have m : Marked F Q u v u w := by
    apply ((Hamilton.singleton u Q).markJoin tail (by rintro _ rfl z; exact z.2 rfl) e).congr
    intro x
    by_cases c : x = u
    · subst x; simp [h.ends.1]
    · simp [c]
  exact ⟨_,_,_,_,imageMark m f fi fm fs,imageMark m g gi gm gt,
    pair u h.ends.1,sym (pair w tail.ends.1.1)⟩

/-- Replace one edge by a strip of disjoint cliques. The connecting
maps may vary at every transition of the strip. -/
theorem ribbon {Q : Y → Y → Prop} (C : Y → V → Prop) {g : Y} (ys : List Y)
    (more : ys ≠ []) (nd : ys.Nodup) (walk : Steps Q (g :: ys))
    (disj : ∀ i ∈ ys, ∀ j ∈ ys, i ≠ j → ∀ x, C i x → C j x → False)
    (full : ∀ i ∈ ys, ∀ x y, C i x → C i y → x ≠ y → Hamilton (C i) R x y)
    (pass : ∀ i ∈ g::ys, ∀ j ∈ ys, Q i j → ∀ x y, C i x → C i y → x ≠ y →
      ∃ u v, C j u ∧ C j v ∧ u ≠ v ∧ R x u ∧ R v y)
    (ha : C g a) (hb : C g b) (ne : a ≠ b) :
    Link (fun x => ∃ i ∈ ys, C i x) R a b := by
  induction ys generalizing g a b with
  | nil => contradiction
  | cons z zs ih =>
    obtain ⟨u,v,cu,cv,diff,enter,leave⟩ :=
      pass g (by simp) z (by simp) walk.1 a b ha hb ne
    have hp := full z (by simp) u v cu cv diff
    refine ⟨u,v,?_,enter,leave⟩
    by_cases endRun : zs = []
    · subst zs; exact hp.congr (by simp)
    have n := List.nodup_cons.mp nd
    obtain ⟨w,e,tail⟩ := hp.uncons diff
    have m : Marked (C z) R u v u w := by
      apply ((Hamilton.singleton u R).markJoin tail (by rintro _ rfl h; exact h.2 rfl) e).congr
      intro x
      by_cases c : x = u
      · subst x; simp [cu]
      · simp [c]
    obtain ⟨p,q,path,first,last⟩ := ih endRun n.2 walk.2
      (fun i hi j hj => disj i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))
      (fun i hi => full i (List.mem_cons_of_mem _ hi))
      (fun i hi j hj => pass i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))
      cu tail.ends.1.1 (Ne.symm tail.ends.1.2)
    apply (m.splice path ?_ first last).congr
    · intro x
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    · rintro x cx ⟨j,hj,cj⟩
      exact disj z (by simp) j (List.mem_cons_of_mem _ hj)
        (fun e => n.1 (e.symm ▸ hj)) x cx cj

end Detour
end Pivot
