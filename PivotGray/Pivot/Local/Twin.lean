module
public import Pivot.Local.TerminalRail

/-!
# A marked traversal of a ladder with two consecutive triangles

The two extra letters either belong to complete rungs of the snake or
both lie on one perimeter. The second case replaces the matching edge
on the prescribed rail by the two extra letters.
-/

@[expose] public section
namespace Pivot
variable {α : Type} {R Q : α → α → Prop} {S : α → Prop} {x y : α}

theorem Steps.intersect {xs : List α} (h : Steps R xs) (g : Steps Q xs) :
    Steps (fun x y => R x y ∧ Q x y) xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys => exact ⟨⟨h.1,g.1⟩,ih h.2 g.2⟩

theorem Hamilton.alternatingLast (h : Hamilton S R x y) (j : Bool) :
    ∃ f : α → Bool, f y = j ∧ Hamilton S (fun x y => R x y ∧ f x ≠ f y) x y := by
  obtain ⟨xs,nd,em,hs,hd,hl⟩ := h
  obtain ⟨f,fy,hf⟩ := alternateColor nd hl j
  exact ⟨f,fy,_,nd,em,hs.intersect hf,hd,hl⟩

theorem Hamilton.transpose (h : Hamilton S R x y)
    (sym : ∀ {x y}, R x y → Q y x) : Hamilton S Q y x := by
  obtain ⟨xs,nd,em,s,hd,hl⟩ := h
  have hs : Steps Q xs.reverse := by
    induction xs generalizing x y S with
    | nil => trivial
    | cons a xs ih =>
      rw [List.reverse_cons]
      cases xs with
      | nil => trivial
      | cons b bs =>
        have last : (b :: bs).getLast? = some y := by simpa using hl
        have tail : Steps Q (b :: bs).reverse := ih (S := fun t => t ∈ b :: bs)
          (x := b) (y := y)
          (List.nodup_cons.mp nd).2 (fun _ => Iff.rfl) s.2 rfl last
        exact tail.join (ys := [a]) (by trivial) (by simp) rfl (sym s.1)
  exact ⟨xs.reverse,(List.reverse_perm _).symm.nodup nd,fun z => by simpa using em z,
    hs,by simpa,by simpa⟩

namespace Corridor
open Letter

variable {a b g h t w : α} {U : α → Prop} {Z i j k l : Letter}

def paint (s : Bool) : Letter := if s then A else X

theorem paint_rail (s : Bool) : Rail (paint s) := by
  cases s <;> simp [Rail,paint]

theorem paint_ne (s : Bool) : paint s ≠ paint (!s) := by cases s <;> decide

def Twin (a b : α) (S : α → Prop) (z : α × Letter) : Prop :=
  S z.1 ∧ (Rail z.2 ∨ z.1 = a ∨ z.1 = b)

/-- A path carries the prescribed edge whenever its rows include the
marked triangle. -/
def Sweep (a b : α) (Z : Letter) (S : α → Prop) (R : α → α → Prop)
    (p q : α × Letter) : Prop :=
  Hamilton (Twin a b S) (StripAdj R) p q ∧
    (S a → Tagged (Twin a b S) (StripAdj R) p q (a,P) (a,Z))

variable {p q r s : α × Letter}

theorem Sweep.rev (v : Sweep a b Z S R p q) (sym : ∀ {x y}, R x y → R y x) :
    Sweep a b Z S R q p :=
  ⟨v.1.rev (fun h => StripAdj.symmOf sym h),
    fun ha => (v.2 ha).rev (fun h => StripAdj.symmOf sym h)⟩

theorem Sweep.congr (v : Sweep a b Z S R p q) (em : ∀ x, S x ↔ U x) :
    Sweep a b Z U R p q := by
  have e : ∀ z, Twin a b S z ↔ Twin a b U z :=
    fun _ => and_congr_left (fun _ => em _)
  exact ⟨v.1.congr e,fun ha => (v.2 ((em _).mpr ha)).congr e⟩

theorem Sweep.join (v : Sweep a b Z S R p q) (w : Sweep a b Z U R r s)
    (ds : ∀ z, S z → U z → False) (edge : StripAdj R q r) :
    Sweep a b Z (fun z => S z ∨ U z) R p s := by
  have dis : ∀ z, Twin a b S z → Twin a b U z → False := fun _ l r => ds _ l.1 r.1
  have em : ∀ z, Twin a b S z ∨ Twin a b U z ↔ Twin a b (fun t => S t ∨ U t) z :=
    fun _ => or_and_right.symm
  refine ⟨(v.1.join w.1 dis edge).congr em,?_⟩
  rintro (hs|hu)
  · exact ((v.2 hs).join w.1 dis edge).congr em
  · exact (v.1.joinTag (w.2 hu) dis edge).congr em

theorem _root_.Pivot.Tagged.path {V : α × Letter → Prop}
    (v : Tagged V (StripAdj R) p q r s) : Hamilton V (StripAdj R) p q :=
  v.elim Marked.path Marked.path

theorem rungSweep (a b x : α) (sym : ∀ {x y}, R x y → R y x)
    (hz : Rail Z) (c : Bool) :
    Sweep a b Z (fun t => t = x) R (x,paint c) (x,paint (!c)) := by
  by_cases special : x = a ∨ x = b
  · have eq : ∀ z : α × Letter, z.1 = x ↔ Twin a b (fun t => t = x) z :=
      fun z => ⟨fun e => ⟨e,.inr (by rw [e]; exact special)⟩,And.left⟩
    have m := (tagRails (R := R) x sym (paint_rail c) (paint_rail (!c)) (paint_ne c) hz).congr eq
    refine ⟨m.path,?_⟩
    intro ax
    change a = x at ax
    subst x
    exact m
  have q := (Hamilton.singleton x R).pairPerimeter sym (paint_ne c)
  refine ⟨q.congr ?_,fun e => (special (.inl e.symm)).elim⟩
  rintro ⟨w,k⟩
  by_cases wx : w = x
  · subst w
    cases c <;> simp [Twin,Rail,paint,special,or_comm]
  · simp [Twin,wx]

def TwinArc (a b : α) (S : α → Prop) (Z : Letter) (z : α × Letter) : Prop :=
  (S z.1 ∧ z.2 = Z) ∨ z = (a,P) ∨ z = (b,P)

/-- One rail with a detour through both extra letters. The marked seam
is on the first or the second side, according to the order of the pair. -/
theorem arcTagged (v : Marked S R x y g h) (hz : Rail Z)
    (pair : (g = a ∧ h = b) ∨ (g = b ∧ h = a)) :
    Tagged (TwinArc a b S Z) (StripAdj R) (x,Z) (y,Z) (a,P) (a,Z) := by
  obtain ⟨L,U,left,right,ds,em,edge⟩ := v
  have gh : g ≠ h := fun e => ds _ left.ends.2 (e.symm ▸ right.ends.1)
  have first := left.rail Z
  have last := right.rail Z
  have extra := (Hamilton.singleton (g,P) (StripAdj R)).join
    (Hamilton.singleton (h,P) (StripAdj R))
    (fun _ p q => gh (congrArg Prod.fst (p.symm.trans q))) (.inl ⟨edge,rfl⟩)
  have d₁ : ∀ z : α × Letter, L z.1 ∧ z.2 = Z → z = (g,P) ∨ z = (h,P) → False := by
    rintro _ z (rfl|rfl) <;> exact hz.neP z.2.symm
  have d₂ : ∀ z : α × Letter, ((L z.1 ∧ z.2 = Z) ∨ z = (g,P) ∨ z = (h,P)) →
      U z.1 ∧ z.2 = Z → False := by
    rintro _ (z|rfl|rfl) t
    · exact ds _ z.1 t.1
    · exact hz.neP t.2.symm
    · exact hz.neP t.2.symm
  have eq : ∀ z : α × Letter,
      ((L z.1 ∧ z.2 = Z) ∨ z = (g,P) ∨ z = (h,P)) ∨ (U z.1 ∧ z.2 = Z) ↔
        TwinArc a b S Z z := by
    intro z
    unfold TwinArc
    rw [← em]
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> grind
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inr (((first.markJoin extra d₁ (.inr ⟨rfl,hz.neP⟩)).joinRight last
      d₂ (.inr ⟨rfl,Ne.symm hz.neP⟩)).congr eq)
  · exact .inl (((first.join extra d₁ (.inr ⟨rfl,hz.neP⟩)).markJoin last
      d₂ (.inr ⟨rfl,Ne.symm hz.neP⟩)).congr eq)

theorem perimeterTagged (v : Marked S R x y g h)
    (sym : ∀ {x y}, R x y → R y x) (hz : Rail Z)
    (pair : (g = a ∧ h = b) ∨ (g = b ∧ h = a)) (f : Bool) :
    Sweep a b Z S R (x,paint f) (x,paint (!f)) := by
  obtain ⟨j,hj,zj⟩ := hz.other
  have path := v.path
  have arc := arcTagged v hz pair
  have back := (path.rev sym).rail j
  have tag : Tagged (Twin a b S) (StripAdj R) (x,Z) (x,j) (a,P) (a,Z) := by
    refine (arc.join back ?_ (.inr ⟨rfl,zj⟩)).congr ?_
    · rintro _ (h|rfl|rfl) t
      · exact zj (h.2.symm.trans t.2)
      · exact hj.neP t.2.symm
      · exact hj.neP t.2.symm
    · have eq : ∀ k, Rail k ↔ k = Z ∨ k = j := by
        intro k; unfold Rail at *; grind
      obtain ⟨L,U,left,right,ds,em,edge⟩ := v
      have gg : S g := (em _).mp (.inl left.ends.2)
      have hh : S h := (em _).mp (.inr right.ends.1)
      have aa : S a ∧ S b := by rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ⟨by assumption,by assumption⟩
      rintro ⟨t,k⟩
      simp only [Twin,TwinArc,Prod.mk.injEq,eq]
      have ne : k ≠ P → k = Z ∨ k = j := fun h => (eq k).mp (Rail.of_neP h)
      grind
  have sw : Sweep a b Z S R (x,Z) (x,j) := ⟨tag.path,fun _ => tag⟩
  have e : (paint f = Z ∧ paint (!f) = j) ∨ (paint f = j ∧ paint (!f) = Z) := by
    have pf := paint_rail f
    have nf := paint_rail (!f)
    have ne := paint_ne f
    unfold Rail at *
    grind
  rcases e with ⟨e,t⟩|⟨e,t⟩
  · rw [e,t]; exact sw
  · rw [e,t]; exact sw.rev sym

/-- Along the position listing, g is exactly the predecessor of h. -/
def Linked (R : α → α → Prop) (g h x y : α) : Prop :=
  R x y ∧ (x = g ↔ y = h)

def Track (R : α → α → Prop) (g h : α) (f : α → Bool) (x y : α) : Prop :=
  Linked R g h x y ∧ f x ≠ f y

variable {f : α → Bool}

theorem Track.back (sym : ∀ {x y}, R x y → R y x)
    (e : Track R g h f x y) : Track R h g f y x :=
  ⟨⟨sym e.1.1,e.1.2.symm⟩,Ne.symm e.2⟩

theorem linkedMark (v : Hamilton S (Linked R g h) x y)
    (xh : x ≠ h) (sh : S h) : Marked S R x y g h := by
  obtain ⟨w,L,U,l,r,ds,em,edge⟩ := v.cutBefore sh xh
  have eq := edge.2.mpr rfl
  subst w
  exact ⟨L,U,l.monoEdges (fun _ _ _ _ e => e.1),r.monoEdges (fun _ _ _ _ e => e.1),
    ds,em,edge.1⟩

theorem perimeterTrack (v : Hamilton S (Track R g h f) x y)
    (sym : ∀ {x y}, R x y → R y x) (hz : Rail Z)
    (pair : (g = a ∧ h = b) ∨ (g = b ∧ h = a)) (xh : x ≠ h) (yg : y ≠ g)
    (c : Bool) : Sweep a b Z S R (x,paint c) (x,paint (!c)) := by
  have path := v.monoEdges (Q := Linked R g h) (fun _ _ _ _ e => e.1)
  by_cases sh : S h
  · exact perimeterTagged (linkedMark path xh sh) sym hz pair c
  have sg : ¬ S g := by
    intro sg
    have rev := path.transpose (Q := Linked R h g) (fun e => ⟨sym e.1,e.2.symm⟩)
    obtain ⟨w,L,U,l,r,ds,em,edge⟩ := rev.cutBefore sg yg
    have eq := edge.2.mpr rfl
    subst w
    exact sh ((em _).mp (.inl l.ends.2))
  have off : ¬ S a ∧ ¬ S b := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨by assumption,by assumption⟩
  have p := (path.monoEdges (Q := R) (fun _ _ _ _ e => e.1)).pairPerimeter sym (paint_ne c)
  refine ⟨p.congr ?_,fun su => (off.1 su).elim⟩
  intro z
  refine and_congr_right fun hz' => ?_
  have na : z.1 ≠ a := fun e => off.1 (e ▸ hz')
  have nb : z.1 ≠ b := fun e => off.2 (e ▸ hz')
  cases c <;> simp [paint,Rail,na,nb,or_comm]

theorem snakeTrack (v : Hamilton S (Track R g h f) x y)
    (sym : ∀ {x y}, R x y → R y x) (a b : α) (hz : Rail Z) :
    Sweep a b Z S R (x,paint (f x)) (y,paint (!f y)) := by
  refine v.inductRows (fun V t w =>
    Sweep a b Z V R (t,paint (f t)) (w,paint (!f w))) ?_ ?_
  · intro t; exact rungSweep a b t sym hz (f t)
  · intro t r w U nt edge _ ih
    exact (rungSweep (R := R) a b t sym hz (f t)).join ih
      (by rintro _ rfl z; exact nt z)
      (.inl ⟨edge.1.1,congrArg paint (Bool.eq_not_of_ne (Ne.symm edge.2)).symm⟩)

theorem snakeTrackInv (v : Hamilton S (Track R g h f) x y)
    (sym : ∀ {x y}, R x y → R y x) (a b : α) (hz : Rail Z) :
    Sweep a b Z S R (x,paint (!f x)) (y,paint (f y)) := by
  have rev := v.transpose (Q := Track R h g f) (fun e => Track.back sym e)
  exact (snakeTrack rev sym a b hz).rev sym

end Corridor
end Pivot
