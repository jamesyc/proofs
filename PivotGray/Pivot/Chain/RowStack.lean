module
public import Pivot.Chain.Excursion
public import Pivot.Local.Bookend

/-! # Inserting layers of a Cartesian product

A cycle in the second factor may be cut at a chosen edge. Every new
layer can then be inserted by cutting a different edge of that cycle.
Neither the parity nor the length of the first factor is prescribed.
-/
@[expose] public section
namespace Pivot.RowStack
variable {X Y : Type} {R : X → X → Prop} {Q : Y → Y → Prop}
  {S : X → Prop} {T : Y → Prop} {a b c : Y} {u v w : X}

def Adj (R : X → X → Prop) (Q : Y → Y → Prop) (p q : X × Y) :=
  (R p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ Q p.2 q.2)

def Level (u : X) (T : Y → Prop) (p : X × Y) := p.1 = u ∧ T p.2

def Block (S : X → Prop) (T : Y → Prop) (p : X × Y) := S p.1 ∧ T p.2

theorem level_iff (p : X × Y) :
    Level u T p ↔ ∃ y, T y ∧ (u,y) = p := by
  obtain ⟨x,y⟩ := p
  simp [Level,eq_comm,and_comm]

theorem lift (R : X → X → Prop) (u : X) (p : Hamilton T Q a b) :
    Hamilton (Level u T) (Adj R Q) (u,a) (u,b) :=
  p.map (fun y => (u,y)) (fun _ _ _ _ e => congrArg Prod.snd e)
    (fun _ _ _ _ h => .inr ⟨rfl,h⟩) level_iff

theorem mark (R : X → X → Prop) (u : X) {d}
    (p : Marked T Q a b c d) : Marked (Level u T) (Adj R Q) (u,a) (u,b) (u,c) (u,d) :=
  Detour.imageMark p (fun y => (u,y)) (fun _ _ _ _ e => congrArg Prod.snd e)
    (fun _ _ _ _ h => .inr ⟨rfl,h⟩) level_iff

theorem stack (rows : Hamilton S R u v) (rs : ∀ {x y}, R x y → R y x)
    (qs : ∀ {x y}, Q x y → Q y x) (ir : ∀ x, ¬ Q x x)
    (cycle : Hamilton T Q a b) (close : Q b a) :
    Hamilton (Block S T) (Adj R Q) (u,a) (u,b) := by
  refine rows.inductRows (fun U x _ => ∀ a b, Hamilton T Q a b → Q b a →
    Hamilton (Block U T) (Adj R Q) (x,a) (x,b)) ?_ ?_ a b cycle close
  · intro x a b p _
    exact lift R x p
  · intro x y z U no edge _ ih a b p rev
    have ne : a ≠ b := by intro e; subst b; exact ir _ rev
    obtain ⟨d,m⟩ := p.cutAfter p.ends.1 ne qs
    have ad : Q a d := by obtain ⟨_,_,_,_,_,_,e⟩ := m; exact e
    have insert := ih a d ((m.rotate rev).rev qs) (qs ad)
    have path := (mark R x m).splice insert
      (fun d hx hy => no (hx.1 ▸ hy.1)) (.inl ⟨edge,rfl⟩) (.inl ⟨rs edge,rfl⟩)
    exact path.congr (fun d => or_and_right.symm)

theorem stackMarked (rows : Hamilton S R u v) (rs : ∀ {x y}, R x y → R y x)
    (qs : ∀ {x y}, Q x y → Q y x) (ir : ∀ x, ¬ Q x x)
    (cycle : Hamilton T Q a b) (close : Q b a) (path : Marked T Q c b a b) :
    Hamilton (Block S T) (Adj R Q) (u,c) (u,b) := by
  by_cases same : u = v
  · subst v
    exact (lift R u path.path).congr (fun d => and_congr_left
      (fun _ => ⟨fun e => e.symm ▸ rows.ends.1,rows.sole d.1⟩))
  obtain ⟨y,e,rest⟩ := rows.uncons same
  have guest := stack (Q := Q) rest rs qs ir cycle close
  have all := (mark R u path).splice guest (fun d hu hr => hr.1.2 hu.1)
    (.inl ⟨e,rfl⟩) (.inl ⟨rs e,rfl⟩)
  refine all.congr ?_
  intro d
  constructor
  · rintro (h | h)
    · exact ⟨h.1.symm ▸ rows.ends.1,h.2⟩
    · exact ⟨h.1.1,h.2⟩
  · rintro ⟨h,t⟩
    by_cases e : d.1 = u
    · exact .inl ⟨e,t⟩
    · exact .inr ⟨⟨h,e⟩,t⟩

theorem adjacent (rows : Hamilton S R u w) (uv : u ≠ w)
    (second : ∀ x, S x → R u x → x = v)
    (rs : ∀ {x y}, R x y → R y x) (qs : ∀ {x y}, Q x y → Q y x)
    (ir : ∀ x, ¬ Q x x) (cycle : Hamilton T Q a b) (close : Q b a)
    (first : Hamilton T Q a c) (path : Marked T Q c b a b) :
    Hamilton (Block S T) (Adj R Q) (u,a) (v,b) := by
  obtain ⟨y,edge,rest⟩ := rows.uncons uv
  have eq := second y rest.ends.1.1 edge
  subst y
  have next := stackMarked (Q := Q) rest rs qs ir cycle close path
  have all := (lift R u first).join next (fun _ hx hy => hy.1.2 hx.1) (.inl ⟨edge,rfl⟩)
  refine all.congr ?_
  intro d
  constructor
  · rintro (h | h)
    · exact ⟨h.1.symm ▸ rows.ends.1,h.2⟩
    · exact ⟨h.1.1,h.2⟩
  · rintro ⟨h,t⟩
    by_cases e : d.1 = u
    · exact .inl ⟨e,t⟩
    · exact .inr ⟨⟨h,e⟩,t⟩

end Pivot.RowStack
