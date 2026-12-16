module
public import Pivot.Local.Corridor

/-!
# A single missing vertex in an interval of the corridor

The missing vertex is always the X-copy; P and A survive at each
triangular position. Intervals with no missing vertex are handled by
the unpunctured strip lemmas.
-/

@[expose] public section
namespace Pivot.Corridor
open Letter

variable {α : Type} {R : α → α → Prop} {S T O : α → Prop}
    {a b c d u x y : α} {i j : Letter}

def Without (V : α × Letter → Prop) (u : α) (z : α × Letter) : Prop :=
  V z ∧ z ≠ (u,X)

theorem Rail.neP (h : Rail i) : i ≠ P := by rcases h with rfl | rfl <;> decide
theorem Rail.of_neP (h : i ≠ P) : Rail i := by
  cases i with
  | X => exact .inl rfl
  | A => exact .inr rfl
  | P => exact (h rfl).elim

theorem ordinarySweep (h : Hamilton S R a b) (hi : Rail i) :
    ∃ j, Rail j ∧ Hamilton (Plain S) (StripAdj R) (a,i) (b,j) := by
  obtain ⟨j,_,p⟩ := h.strip_from pair ((mem_pair _).mpr hi)
  exact ⟨j,(mem_pair _).mp p.ends.2.2,
    p.congr (fun _ => and_congr_right (fun _ => mem_pair _))⟩

private theorem ordFirst (h : Hamilton S R u b) :
    ∃ j, Rail j ∧ Hamilton (Without (Plain S) u) (StripAdj R) (u,A) (b,j) := by
  have one := Hamilton.singleton (u,A) (StripAdj R)
  by_cases ub : u = b
  · subst b
    refine ⟨A,.inr rfl,one.congr ?_⟩
    rintro ⟨t,k⟩
    have iff : S t ↔ t = u := ⟨h.sole _,fun e => e.symm ▸ h.ends.1⟩
    simp only [Without,Plain,Rail,iff,Prod.mk.injEq]
    grind
  obtain ⟨x,e,tail⟩ := h.uncons ub
  obtain ⟨j,hj,p⟩ := ordinarySweep tail (.inr rfl)
  refine ⟨j,hj,(one.join p (by rintro _ rfl ht; exact ht.1.2 rfl)
    (.inl ⟨e,rfl⟩)).congr ?_⟩
  rintro ⟨t,k⟩
  by_cases eq : t = u
  · subst t; simp [Without,Plain,Rail,h.ends.1]; grind
  · simp [Without,Plain,eq]

/-- A punctured ordinary strip may enter and leave on some pair of rails. -/
theorem ordinaryGap (h : Hamilton S R a b) (hu : S u) (sym : ∀ {x y}, R x y → R y x) :
    ∃ i j, Rail i ∧ Rail j ∧
      Hamilton (Without (Plain S) u) (StripAdj R) (a,i) (b,j) := by
  by_cases e : a = u
  · subst a
    obtain ⟨j,hj,p⟩ := ordFirst h
    exact ⟨A,j,.inr rfl,hj,p⟩
  obtain ⟨p,L,U,l,r,ds,em,edge⟩ := h.cutBefore hu e
  obtain ⟨i,hi,q⟩ := ordinarySweep (l.rev sym) (.inr rfl)
  obtain ⟨j,hj,t⟩ := ordFirst r
  have first := q.rev (fun h => StripAdj.symmOf sym h)
  refine ⟨i,j,hi,hj,(first.join t (fun _ a b => ds _ a.1 b.1.1)
    (.inl ⟨edge,rfl⟩)).congr ?_⟩
  intro z
  constructor
  · rintro (a|b)
    · exact ⟨⟨(em _).mp (.inl a.1),a.2⟩,fun e =>
        ds _ a.1 (by rw [e]; exact r.ends.1)⟩
    · exact ⟨⟨(em _).mp (.inr b.1.1),b.1.2⟩,b.2⟩
  · rintro ⟨⟨hz,hk⟩,ne⟩
    exact ((em _).mpr hz).elim (fun a => .inl ⟨a,hk⟩) (fun b => .inr ⟨⟨b,hk⟩,ne⟩)

def Small (k : Letter) : Prop := k = P ∨ k = A

theorem Small.complement (hi : Small i) : ∃ j, Small j ∧ i ≠ j := by
  rcases hi with rfl | rfl
  · exact ⟨A,.inr rfl,by decide⟩
  · exact ⟨P,.inl rfl,by decide⟩

theorem Small.neX (hi : Small i) : i ≠ X := by rcases hi with rfl | rfl <;> decide

theorem shortRow (u : α) (R : α → α → Prop) (hi : Small i) (hj : Small j) (ij : i ≠ j) :
    Hamilton (fun z : α × Letter => z.1 = u ∧ z.2 ≠ X) (StripAdj R) (u,i) (u,j) := by
  have p := (Hamilton.singleton (u,i) (StripAdj R)).join
    (Hamilton.singleton (u,j) (StripAdj R))
    (fun _ a b => ij (congrArg Prod.snd (a.symm.trans b))) (.inr ⟨rfl,ij⟩)
  apply p.congr
  rintro ⟨t,k⟩
  simp only [Prod.mk.injEq]
  unfold Small at hi hj
  cases k <;> grind

/-- Starting on the punctured row itself, traverse the rest across the
only available rung. -/
theorem triFirst (h : Hamilton S R u b) (sym : ∀ {x y}, R x y → R y x)
    (hi : Small i) (hj : Small j) (ij : i ≠ j) :
    Hamilton (Without (Full S) u) (StripAdj R) (u,i) (u,j) := by
  by_cases ub : u = b
  · subst b
    refine (shortRow u R hi hj ij).congr ?_
    rintro ⟨t,k⟩
    have iff : S t ↔ t = u := ⟨h.sole _,fun e => e.symm ▸ h.ends.1⟩
    simp only [Without,Full,iff]
    grind
  obtain ⟨x,e,tail⟩ := h.uncons ub
  have first := (Hamilton.singleton (u,i) (StripAdj R)).join (fullReturn tail sym ij)
    (by rintro _ rfl a; exact a.2 rfl) (.inl ⟨e,rfl⟩)
  refine (first.join (Hamilton.singleton (u,j) (StripAdj R)) ?_
    (.inl ⟨sym e,rfl⟩)).congr ?_
  · rintro _ (h | h) rfl
    · exact ij (congrArg Prod.snd h.symm)
    · exact h.2 rfl
  · rintro ⟨t,k⟩
    by_cases tu : t = u
    · subst t
      simp only [Without,Full,Prod.mk.injEq,h.ends.1,true_and,ne_eq,
        not_true_eq_false,or_false]
      unfold Small at hi hj
      cases k <;> grind
    · simp [Without,Full,tu]

/-- A path through the first triangle returning to its X-copy. When the
puncture is the very next row, insert the tail across P-A. Otherwise use
the available edge from the second small letter to X. -/
theorem triReturn (h : Hamilton S R a b) (hu : S u) (au : a ≠ u)
    (sym : ∀ {x y}, R x y → R y x) (hi : Small i) :
    Hamilton (Without (Full S) u) (StripAdj R) (a,i) (a,X) := by
  refine h.inductRows (fun V x _ => V u → x ≠ u → ∀ k, Small k →
    Hamilton (Without (Full V) u) (StripAdj R) (x,k) (x,X)) ?_ ?_ hu au i hi
  · intro x e ne; exact (ne e.symm).elim
  intro x y z V nx e tail ih hv xu k hk
  have vu : V u := hv.resolve_left (Ne.symm xu)
  obtain ⟨l,hl,kl⟩ := hk.complement
  have singleton := Hamilton.singleton (x,k) (StripAdj R)
  have sm := Hamilton.singleton (x,l) (StripAdj R)
  have final := Hamilton.singleton (x,X) (StripAdj R)
  have path : Hamilton (fun t => t = (x,k) ∨ t = (x,l) ∨
      Without (Full V) u t ∨ t = (x,X)) (StripAdj R) (x,k) (x,X) := by
    by_cases yu : y = u
    · subst y
      have mid := triFirst tail sym hk hl kl
      have after := sm.join final (fun _ p q => hl.neX (congrArg Prod.snd (p.symm.trans q)))
        (.inr ⟨rfl,hl.neX⟩)
      have pre := singleton.join mid (by rintro _ rfl a; exact nx a.1) (.inl ⟨e,rfl⟩)
      refine (pre.join after ?_ (.inl ⟨sym e,rfl⟩)).congr ?_
      · rintro _ (a|a) (rfl|rfl)
        · exact kl (congrArg Prod.snd a.symm)
        · exact hk.neX (congrArg Prod.snd a.symm)
        · exact nx a.1
        · exact nx a.1
      · intro z
        simp only [or_assoc,or_left_comm,or_comm]
    · have mid := ih vu yu l hl
      have pre := singleton.join sm (fun _ p q => kl (congrArg Prod.snd (p.symm.trans q)))
        (.inr ⟨rfl,kl⟩)
      have after := mid.join final (by rintro _ a rfl; exact nx a.1) (.inl ⟨sym e,rfl⟩)
      refine (pre.join after ?_ (.inl ⟨e,rfl⟩)).congr ?_
      · rintro _ (rfl|rfl) (a|a)
        · exact nx a.1
        · exact hk.neX (congrArg Prod.snd a)
        · exact nx a.1
        · exact hl.neX (congrArg Prod.snd a)
      · intro t; exact or_assoc
  apply path.congr
  rintro ⟨t,c⟩
  by_cases tx : t = x
  · subst t
    simp [Without,Full,xu,nx]
    unfold Small at hk hl
    cases c <;> grind
  · simp [Without,Full,tx]

/-- Traverse a punctured strip from an intact end with a rail label.
If the last position is the puncture, finish there on A; otherwise on P. -/
theorem triAcross (h : Hamilton S R a b) (hu : S u) (au : a ≠ u)
    (hi : Rail i) (sym : ∀ {x y}, R x y → R y x) :
    ∃ j, ((b = u ∧ j = A) ∨ (b ≠ u ∧ j = P)) ∧
      Hamilton (Without (Full S) u) (StripAdj R) (a,i) (b,j) := by
  obtain ⟨p,L,U,left,right,ds,em,edge⟩ := h.cutBefore hu au
  have pre := fullAcross left (.inr hi.neP)
  obtain ⟨j,cases',post⟩ : ∃ j, ((b = u ∧ j = A) ∨ (b ≠ u ∧ j = P)) ∧
      Hamilton (Without (Full U) u) (StripAdj R) (u,P) (b,j) := by
    by_cases ub : u = b
    · subst b
      exact ⟨A,.inl ⟨rfl,rfl⟩,triFirst right sym (.inl rfl) (.inr rfl) (by decide)⟩
    obtain ⟨y,e,tail⟩ := right.uncons ub
    have first := shortRow u R (i := P) (j := A) (.inl rfl) (.inr rfl) (by decide)
    have rest := fullAcross (i := A) (j := P) tail (.inr (by decide))
    refine ⟨P,.inr ⟨Ne.symm ub,rfl⟩,
      (first.join rest (fun _ l r => r.2 l.1) (.inl ⟨e,rfl⟩)).congr ?_⟩
    rintro ⟨t,k⟩
    by_cases tu : t = u
    · subst t
      simp [Without,Full,right.ends.1]
    · simp [Without,Full,tu]
  refine ⟨j,cases',(pre.join post (fun _ l r => ds _ l r.1)
    (.inl ⟨edge,rfl⟩)).congr ?_⟩
  intro z
  constructor
  · rintro (l|r)
    · exact ⟨(em _).mp (.inl l),fun e => ds _ l (by rw [e]; exact right.ends.1)⟩
    · exact ⟨(em _).mp (.inr r.1),r.2⟩
  · rintro ⟨hz,ne⟩
    exact ((em _).mpr hz).elim Or.inl (fun r => .inr ⟨r,ne⟩)

end Pivot.Corridor
