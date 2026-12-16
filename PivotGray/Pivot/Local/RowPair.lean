module
public import Pivot.Local.Chord
public import Pivot.Chain.Weave

/-!
# Replacing the first or the last two rows

The parity of a particular listing is never needed. A reflected sweep
enters its first row at one of the two ports. Taking the first two rows
as a single block allows either continuation.
-/

@[expose] public section
namespace Pivot

def RowUnion {I V : Type} (S : I → Prop) (F : I → V → Prop) (z : V) : Prop :=
  ∃ i, S i ∧ F i z

structure RowPair {I V : Type} (S : I → Prop) (Q : I → I → Prop)
    (F : I → V → Prop) (R : V → V → Prop) (l r : I → V) : Prop where
  symQ : ∀ {x y}, Q x y → Q y x
  symR : ∀ {x y}, R x y → R y x
  dis : ∀ i, S i → ∀ j, S j → i ≠ j → ∀ z, F i z → F j z → False
  single : ∀ i, S i → Hamilton (F i) R (l i) (r i)
  seamL : ∀ i j, Q i j → R (l i) (l j)
  seamR : ∀ i j, Q i j → R (r i) (r j)

namespace RowPair
variable {I V : Type} {S T U : I → Prop} {Q : I → I → Prop}
    {F : I → V → Prop} {R : V → V → Prop} {l r : I → V}
    {x y p q : I} {a b c d z : V}

theorem pair (g : RowPair S Q F R l r)
    (sx : S x) (sy : S y) (e : x ≠ y)
    (u : Hamilton (F x) R a b) (v : Hamilton (F y) R c d) (link : R b c) :
    Hamilton (fun z => F x z ∨ F y z) R a d :=
  u.join v (g.dis _ sx _ sy e) link

theorem merge (g : RowPair S Q F R l r)
    (sub : ∀ i, T i → S i) (sx : S x) (sy : S y)
    (off : ∀ i, T i → i ≠ x ∧ i ≠ y)
    (u : Hamilton (fun z => F x z ∨ F y z) R a b)
    (v : Hamilton (RowUnion T F) R c d) (link : R b c)
    (all : ∀ i, i = x ∨ i = y ∨ T i ↔ S i) :
    Hamilton (RowUnion S F) R a d := by
  refine (u.join v ?_ link).congr ?_
  · rintro z hz ⟨i,hi,fi⟩
    exact hz.elim (g.dis i (sub _ hi) x sx (off i hi).1 z fi)
      (g.dis i (sub _ hi) y sy (off i hi).2 z fi)
  · intro z
    constructor
    · rintro ((a|b)|⟨i,hi,t⟩)
      · exact ⟨x,sx,a⟩
      · exact ⟨y,sy,b⟩
      · exact ⟨i,sub i hi,t⟩
    · rintro ⟨i,hi,hz⟩
      rcases (all i).mpr hi with rfl | rfl | h
      · exact .inl (.inl hz)
      · exact .inl (.inr hz)
      · exact .inr ⟨i,h,hz⟩

/-- A terminal row with a fixed entering port determines one of the
two possible starting ports. -/
theorem choose (g : RowPair S Q F R l r) (path : Hamilton T Q x y)
    (sub : ∀ i, T i → S i) (endR : Hamilton (F y) R (r y) z) :
    ∃ p, (p = l x ∨ p = r x) ∧ Hamilton (RowUnion T F) R p z := by
  refine path.inductRows (fun U i j => (∀ w, U w → S w) →
    Hamilton (F j) R (r j) z →
    ∃ p, (p = l i ∨ p = r i) ∧ Hamilton (RowUnion U F) R p z) ?_ ?_ sub endR
  · intro i _ e
    exact ⟨_,.inr rfl,e.congr (fun t => by simp [RowUnion])⟩
  intro i j k U ni e _ ih sub last
  have si := sub i (.inl rfl)
  have su : ∀ w, U w → S w := fun w h => sub w (.inr h)
  obtain ⟨p,hp,t⟩ := ih su last
  have ds : ∀ z, F i z → RowUnion U F z → False := by
    rintro w h ⟨v,hv,f⟩
    exact g.dis _ si v (su _ hv) (fun eq => ni (eq.symm ▸ hv)) _ h f
  have em : ∀ w, F i w ∨ RowUnion U F w ↔ RowUnion (fun a => a = i ∨ U a) F w := by
    intro w
    constructor
    · rintro (a|⟨b,hb,f⟩)
      · exact ⟨_,.inl rfl,a⟩
      · exact ⟨b,.inr hb,f⟩
    · rintro ⟨b,rfl|hb,f⟩
      · exact .inl f
      · exact .inr ⟨b,hb,f⟩
  rcases hp with rfl | rfl
  · exact ⟨_,.inr rfl,(((g.single _ si).rev g.symR).join t ds (g.seamL i j e)).congr em⟩
  · exact ⟨_,.inl rfl,((g.single _ si).join t ds (g.seamR i j e)).congr em⟩

/-- The order has only two rows, so use the ordinary reflected seam. -/
private theorem onlyTwo (g : RowPair S Q F R l r)
    (path : Hamilton S Q x y) (ne : x ≠ y)
    (tail : Hamilton (fun t => S t ∧ t ≠ x) Q y y)
    (edge : Q x y) (last : Hamilton (F y) R (r y) z) :
    Hamilton (RowUnion S F) R (l x) z := by
  obtain ⟨sx,sy⟩ := path.ends
  apply (g.pair sx sy ne (g.single _ sx) last (g.seamR _ _ edge)).congr
  intro w
  constructor
  · exact fun h => h.elim (fun a => ⟨x,sx,a⟩) (fun b => ⟨y,sy,b⟩)
  · rintro ⟨i,si,f⟩
    by_cases ix : i = x
    · exact .inl (ix ▸ f)
    · exact .inr (tail.sole i ⟨si,ix⟩ ▸ f)

theorem firstTwo (g : RowPair S Q F R l r) (path : Hamilton S Q x y) (ne : x ≠ y)
    (last : Hamilton (F y) R (r y) z)
    (solve : ∀ p, S p → p ≠ y → Q x p → Hamilton (fun t => F x t ∨ F p t) R (l x) (r p)) :
    Hamilton (RowUnion S F) R (l x) z := by
  obtain ⟨p,xp,tail⟩ := path.uncons ne
  by_cases py : p = y
  · subst p; exact g.onlyTwo path ne tail xp last
  obtain ⟨q,pq,rest⟩ := tail.uncons py
  obtain ⟨sx,_⟩ := path.ends
  obtain ⟨sp,px⟩ := tail.ends.1
  obtain ⟨b,hb,h⟩ := g.choose rest (fun _ h => h.1.1) last
  have all : ∀ i, i = x ∨ i = p ∨ ((S i ∧ i ≠ x) ∧ i ≠ p) ↔ S i := by
    intro i; grind
  rcases hb with rfl|rfl
  · exact g.merge (fun _ h => h.1.1) sx sp (fun _ h => ⟨h.1.2,h.2⟩)
      (g.pair sx sp (Ne.symm px) (g.single _ sx) ((g.single _ sp).rev g.symR)
        (g.seamR _ _ xp)) h (g.seamL _ _ pq) all
  · exact g.merge (fun _ h => h.1.1) sx sp (fun _ h => ⟨h.1.2,h.2⟩)
      (solve p sp py xp) h (g.seamR _ _ pq) all

theorem lastTwo (g : RowPair S Q F R l r) (path : Hamilton S Q x y) (ne : x ≠ y)
    (last : Hamilton (F y) R (r y) z)
    (solve : ∀ p, S p → p ≠ x → Q p y → Hamilton (fun t => F p t ∨ F y t) R (r p) z) :
    Hamilton (RowUnion S F) R (l x) z := by
  obtain ⟨p,yp,tail⟩ := (path.rev g.symQ).uncons (Ne.symm ne)
  obtain ⟨sx,sy⟩ := path.ends
  obtain ⟨sp,py⟩ := tail.ends.1
  by_cases px : p = x
  · subst p
    apply (g.pair sx sy ne (g.single _ sx) last (g.seamR _ _ (g.symQ yp))).congr
    intro w
    constructor
    · exact fun h => h.elim (fun a => ⟨x,sx,a⟩) (fun b => ⟨y,sy,b⟩)
    · rintro ⟨i,si,f⟩
      by_cases iy : i = y
      · exact .inr (iy ▸ f)
      · exact .inl (tail.sole i ⟨si,iy⟩ ▸ f)
  obtain ⟨q,pq,rest⟩ := tail.uncons px
  obtain ⟨b,hb,h⟩ := g.choose rest (fun _ h => h.1.1) ((g.single _ sx).rev g.symR)
  have all : ∀ i, i = p ∨ i = y ∨ ((S i ∧ i ≠ y) ∧ i ≠ p) ↔ S i := by
    intro i; grind
  apply Hamilton.rev (R := R) _ g.symR
  rcases hb with rfl | rfl
  · exact g.merge (fun _ h => h.1.1) sp sy (fun _ h => ⟨h.2,h.1.2⟩)
      ((g.pair sp sy py (g.single _ sp) last (g.seamR _ _ (g.symQ yp))).rev g.symR)
      h (g.seamL _ _ pq) all
  · exact g.merge (fun _ h => h.1.1) sp sy (fun _ h => ⟨h.2,h.1.2⟩)
      ((solve p sp px (g.symQ yp)).rev g.symR) h (g.seamR _ _ pq) all

end RowPair
end Pivot
