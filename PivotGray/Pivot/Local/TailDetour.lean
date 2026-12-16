module
public import Pivot.Local.ChangedEnd

/-!
# A detour returning before an odd terminal interval

Double the interval up to the return point by taking its perimeter.
The unused part ends in the prescribed odd subgraph, which permits
either choice of the final layer in the remaining double.
-/
@[expose] public section
namespace Pivot.Hamilton

variable {α : Type} {S T D : α → Prop} {R : α → α → Prop} {l r u v w a b : α}

private theorem splitSuffix (p : Hamilton S R l u) (q : Hamilton T R v r)
    (dis : ∀ x, S x → T x → False) (seam : R u v)
    (sym : ∀ {x y}, R x y → R y x) (odd : OddEdge T R) (hw : S w) :
    Hamilton (fun z : α × Bool => S z.1 ∨ T z.1) (StripAdj R) (w,true) (r,true) := by
  by_cases e : w = u
  · subst w
    exact ((p.rev sym).perimeter sym true).join (q.doubleCorrect sym odd false true)
      (fun _ hs ht => dis _ hs ht) (.inl ⟨seam,rfl⟩)
  obtain ⟨t,L,U,left,right,away,em,edge⟩ := p.cutAfter hw e sym
  have tail := right.join q (fun x hu ht => dis x ((em x).mp (.inr hu)) ht) seam
  have plus : OddEdge (fun x => U x ∨ T x) R := by
    intro f
    obtain ⟨x,y,hx,hy,ne,h,same⟩ := odd f
    exact ⟨x,y,.inr hx,.inr hy,ne,h,same⟩
  have start := (left.rev sym).perimeter sym true
  have last := tail.doubleCorrect sym plus false true
  refine (start.join last ?_ (.inl ⟨edge,rfl⟩)).congr ?_
  · rintro x hl (hu|ht)
    · exact away _ hl hu
    · exact dis _ ((em _).mp (.inl hl)) ht
  · intro z;rw [← or_assoc,em]

theorem detourSuffix (p : Hamilton S R l u) (q : Hamilton T R v r)
    (dis : ∀ x, S x → T x → False) (seam : R u v)
    (sym : ∀ {x y}, R x y → R y x) (odd : OddEdge T R) (hw : S w) (ne : l ≠ w) :
    Hamilton (fun z : α × Bool => (S z.1 ∨ T z.1) ∧ z.1 ≠ l) (StripAdj R) (w,true) (r,true) := by
  have lu : l ≠ u := by
    rintro rfl
    exact ne (p.sole _ hw).symm
  obtain ⟨j,_,tail⟩ := p.uncons lu
  have d := splitSuffix tail q (fun x h => dis x h.1) seam sym odd ⟨hw,Ne.symm ne⟩
  refine d.congr ?_
  intro z
  have ban : T z.1 → z.1 ≠ l := fun hz e => dis _ p.ends.1 (e ▸ hz)
  exact ⟨fun h => h.elim (fun e => ⟨.inl e.1,e.2⟩) (fun e => ⟨.inr e,ban e⟩),
    fun h => h.1.elim (fun e => .inl ⟨e,h.2⟩) Or.inr⟩

theorem sideDetour (hl : S l) (p : Hamilton D R a b) (enter : R l a) (leave : R b w)
    (dis : ∀ x, S x → D x → False)
    (last : Hamilton (fun z : α × Bool => S z.1 ∧ z.1 ≠ l) (StripAdj R) (w,true) (r,true)) :
    Hamilton (Double S (fun x => S x ∨ D x)) (StripAdj R) (l,false) (r,true) := by
  have front := (Hamilton.singleton (l,false) (StripAdj R)).join
    (Hamilton.singleton (l,true) (StripAdj R)) (by simp) (.inr ⟨rfl,by simp⟩)
  have first : Hamilton (fun z : α × Bool => z.1 = l) (StripAdj R) (l,false) (l,true) := by
    apply front.congr
    rintro ⟨t,_|_⟩ <;> simp
  have middle := first.join (p.rail true)
    (fun z hz hd => dis _ (hz.symm ▸ hl) hd.1) (.inl ⟨enter,rfl⟩)
  refine (middle.join last ?_ (.inl ⟨leave,rfl⟩)).congr ?_
  · rintro z (eq|hd) hs
    · exact hs.2 eq
    · exact dis _ hs.1 hd.1
  · rintro ⟨x,i⟩
    cases i <;> simp [Double] <;> grind

end Pivot.Hamilton
