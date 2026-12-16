module
public import Pivot.Local.ClockParallel
public import Pivot.Chain.CyclicEntry

/-!
# Opening the second row at a projection

In a two-row problem write U,V for the two parts avoiding the terminal
exit, D,E for the respective parts using it. The projection replaces
the terminal choice by this exit. If V has at least two images, its
listing can be opened with distinct images at its ends.
-/

@[expose] public section
namespace Pivot

variable {α : Type} {R : α → α → Prop} {S T : α → Prop} {a b t : α}

theorem Marked.rail {u v : α} (m : Marked S R a b u v) (d : Bool) :
    Marked (fun z : α × Bool => S z.1 ∧ z.2 = d) (StripAdj R) (a,d) (b,d) (u,d) (v,d) := by
  obtain ⟨L,B,p,q,dis,em,edge⟩ := m
  refine ⟨_,_,p.rail d,q.rail d,fun x h g => dis x.1 h.1 g.1,?_,.inl ⟨edge,rfl⟩⟩
  intro z
  simp only [← em,or_and_right]

/-- A projected endpoint can be retained in one fibre, while moving the
other endpoint to a different fibre. -/
theorem Hamilton.distinctImages (p : Hamilton S R a b) (sym : ∀ {x y}, R x y → R y x)
    (f : α → α) (clique : ∀ x, S x → f x = f a → x ≠ a → R x a)
    (multi : ∃ x, S x ∧ f x ≠ f a) :
    ∃ x y, f x = f a ∧ f y ≠ f a ∧ Hamilton S R x y := by
  by_cases same : f b = f a
  · have ba : b ≠ a := by
      rintro rfl
      obtain ⟨x,hx,ne⟩ := multi
      exact ne (congrArg f (p.sole x hx))
    obtain ⟨x,y,hx,hy,m⟩ := p.crossing (fun x => f x = f a) rfl multi
    exact ⟨x,y,hx,hy,(m.rotate (clique b p.ends.2 same ba)).rev sym⟩
  · exact ⟨a,b,rfl,same,p⟩

/-- Open the E path at the predecessor of the second attachment.
No assumption that V is contained in the first row occurs. -/
theorem Hamilton.openProjection {u v : α} (p : Hamilton S R a b)
    (q : Hamilton T R u v) (sym : ∀ {x y}, R x y → R y x)
    (dis : ∀ x, T x → S x → False) (f : α → α)
    (lift : ∀ x, T x → S (f x) ∧ R x (f x)) (hu : f u = a) (hv : f v ≠ a) :
    ∃ w, S w ∧ Hamilton (fun z => T z ∨ S z) R w b := by
  obtain ⟨w,L,H,pre,post,apart,em,_⟩ := p.cutBefore (lift v q.ends.2).1 (Ne.symm hv)
  have first := (pre.rev sym).join q (fun x h g => dis x g ((em x).mp (.inl h)))
    (sym (hu ▸ (lift u q.ends.1).2 : R u a))
  refine ⟨w,(em w).mp (.inl pre.ends.2),(first.join post ?_ (lift v q.ends.2).2).congr ?_⟩
  · rintro x (h|h) g
    · exact apart _ h g
    · exact dis _ h ((em x).mp (.inr g))
  · intro x
    rw [← em]
    exact or_assoc.trans (or_left_comm)

theorem Hamilton.doubleJoin (p : Hamilton S R a t) (q : Hamilton T R t b) :
    Hamilton (Double S T) (StripAdj R) (a,false) (b,true) := by
  apply ((p.rail false).join (q.rail true)
    (fun _ h g => Bool.noConfusion (h.2.symm.trans g.2)) (.inr ⟨rfl,by simp⟩)).congr
  rintro ⟨x,d⟩
  cases d <;> simp [Double]

/-- Insert an entire unused part of the first row at the last edge in
the second row. The set D may be a punctured corridor. -/
theorem Hamilton.doubleInsert {D : α → Prop} (p : Hamilton S R a t)
    (q : Hamilton T R t b) (dis : ∀ x, S x → D x → False)
    (ne : t ≠ b) (insert : ∀ x, T x → R x b → Hamilton D R x b) :
    Hamilton (Double (fun x => S x ∨ D x) T) (StripAdj R) (a,false) (b,true) := by
  obtain ⟨w,m⟩ := q.cutBefore q.ends.2 ne
  have hw : T w ∧ R w b := by
    obtain ⟨_,_,left,_,_,em,e⟩ := m
    exact ⟨(em _).mp (.inl left.ends.2),e⟩
  have guest := (insert _ hw.1 hw.2).rail false
  have path := (m.rail true).splice guest
    (fun _ h g => Bool.noConfusion (h.2.symm.trans g.2)) (.inr ⟨rfl,by simp⟩)
    (.inr ⟨rfl,by simp⟩)
  refine ((p.rail false).join path ?_ (.inr ⟨rfl,by simp⟩)).congr ?_
  · rintro x h (g|g)
    · exact Bool.noConfusion (h.2.symm.trans g.2)
    · exact dis _ h.1 g.1
  · rintro ⟨x,d⟩
    cases d <;> simp [Double]

structure Aperture (U D V E : α → Prop) (R : α → α → Prop) (l r u : α) (f : α → α) : Prop where
  sym : ∀ {x y}, R x y → R y x
  leftX : Hamilton U R l u
  leftY : ∃ v, Hamilton V R l v
  rightY : Hamilton E R (f l) r
  apartX : ∀ x, U x → D x → False
  apartY : ∀ x, V x → E x → False
  entry : D (f u)
  seam : R u (f u)
  project : ∀ x, V x → E (f x) ∧ R x (f x)
  clique : ∀ x, V x → f x = f l → x ≠ l → R x l
  terminal : ∀ x, V x → ¬ R x r
  single : (∀ x, V x → f x = f l) → ∀ x, U x → x = l
  flexible : ∀ x, E x → x ≠ f u → Hamilton D R (f u) x
  full : ∀ x, E x → R x r → Hamilton D R x r
  gap : ∀ x, E x → R x r → Hamilton (fun y => D y ∧ y ≠ f u) R x r

namespace Aperture

variable {U D V E : α → Prop} {l r u : α} {f : α → α}

theorem solve (A : Aperture U D V E R l r u f) :
    Hamilton (Double (fun z => U z ∨ D z) (fun z => V z ∨ E z))
      (StripAdj R) (l,false) (r,true) := by
  obtain ⟨v,left⟩ := A.leftY
  have lastD : ∀ x, V x ∨ E x → R x r → E x :=
    fun x hx e => hx.resolve_left (fun h => A.terminal _ h e)
  by_cases many : ∃ x, V x ∧ f x ≠ f l
  · obtain ⟨x,y,hx,hy,opened⟩ := left.distinctImages A.sym f A.clique many
    obtain ⟨w,hw,path⟩ := A.rightY.openProjection opened A.sym A.apartY f A.project hx hy
    by_cases direct : w = f u
    · subst w
      have up := A.leftX.join (Hamilton.singleton (f u) R)
        (by rintro _ h rfl; exact A.apartX _ h A.entry)
        A.seam
      have ne : f u ≠ r := by
        intro e
        rw [e] at path
        have lv : l = r := path.sole l (.inl left.ends.1)
        exact A.apartY _ left.ends.1 (lv.symm ▸ A.rightY.ends.2)
      have rest := up.doubleInsert path
        (D := fun x => D x ∧ x ≠ f u)
        (by rintro _ (h|h) g; exact A.apartX _ h g.1; exact g.2 h)
        ne (fun t ht e => A.gap t (lastD _ ht e) e)
      apply rest.congr
      rintro ⟨t,b⟩
      cases b <;> simp [Double]
      by_cases eq : t = f u
      · subst t
        simp [show D (f u) from A.entry]
      · simp [eq]
    · have rest := A.flexible w hw direct
      exact (A.leftX.join rest A.apartX A.seam).doubleJoin path
  · have only : ∀ x, V x → f x = f l :=
      fun x hx => Classical.byContradiction fun e => many ⟨x,hx,e⟩
    have eq := A.single only _ A.leftX.ends.2
    have entry := (A.project v left.ends.2).2
    rw [only _ left.ends.2] at entry
    have path := left.join A.rightY A.apartY entry
    have first : Hamilton U R l l := eq ▸ A.leftX
    have ne : l ≠ r := fun e => A.apartY l left.ends.1 (e.symm ▸ A.rightY.ends.2)
    exact first.doubleInsert path A.apartX ne (fun x h e => A.full x (lastD _ h e) e)

end Aperture
end Pivot

