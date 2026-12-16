module
public import Pivot.Chain.Rim

/-!
# Rows reaching the first vertex

The two-row start has a fixed exit independently of the terminal
choices.  Inducting backwards gives both possible exits for every
nonsingleton initial block; no cardinality parity test is needed.
-/
@[expose] public section
namespace Pivot.Rim

variable {α : Type} {R : α → α → Prop} (B : α → List Nat)
  {l p r : α} {d : Nat} {S : α → Prop}

def Z (D : Bool) (z : α) := if D then F z else Y z

theorem zSlide (D : Bool) (e : R p r) : Next R (Z D p) (Z D r) := by
  cases D <;> exact slide e

theorem ordinary (R : α → α → Prop) (D : Bool) (z : α) :
    Hamilton (Red B D z) (Next R) (A z) (Z D z) := by
  have q := (Hamilton.singleton (A z) (Next R)).join (corePath B R z)
    (by grind [Core,Back]) (front (by nofun) rfl rfl)
  cases D with
  | false => exact q.congr (by grind [Red])
  | true =>
    exact (q.join (Hamilton.singleton (F z) _) (by grind [Core,Back])
      (rear (by nofun) rfl rfl)).congr (by grind [Red])

theorem start (R : α → α → Prop) (D : Bool) (hd : d ∈ B l) :
    Marked (Red B D l) (Next R) (W l d false) (A l) (Y l) (X l) := by
  have q : Hamilton (fun v => Back B l v ∨ (D ∧ v = F l)) (Next R)
      (W l d false) (if D then F l else W l d true) := by
    cases D with
    | false => exact (backPath B R hd).congr (by simp)
    | true =>
      exact ((backPath B R hd).join (Hamilton.singleton (F l) _)
        (by grind [Back]) (rear (by nofun) rfl rfl)).congr (by simp)
  have t := q.join (Hamilton.singleton (Y l) _) (by grind [Back])
    (by cases D <;> exact rear (by nofun) rfl rfl)
  have u := (Hamilton.singleton (X l) (Next R)).join (Hamilton.singleton (A l) _)
    (by grind) (front (by nofun) rfl rfl)
  exact (t.markJoin u (by grind [Back]) (rung (by decide))).congr
    (by grind [Red,Core])

theorem firstTwo (s : ∀ {i j}, R i j → R j i) (D : Bool)
    (hd : d ∈ B l) (lp : R l p) (ne : p ≠ l) :
    Hamilton (fun v => Red B D l v ∨ Red B D p v) (Next R)
      (W l d false) (A p) := by
  have sy := (backPath B R hd).join (Hamilton.singleton (Y l) _)
    (by grind [Back]) (rear (by nofun) rfl rfl)
  have sz : Hamilton (fun v => (Back B l v ∨ v = Y l) ∨ (D ∧ v = F l))
      (Next R) (W l d false) (Z D l) := by
    cases D with
    | false => exact sy.congr (by simp)
    | true =>
      exact (sy.join (Hamilton.singleton (F l) _) (by grind [Back])
        (rear (by nofun) rfl rfl)).congr (by simp)
  have px : Hamilton (fun v => Core B p v ∨ (D ∧ v = F p)) (Next R)
      (Z D p) (X p) := by
    have t := (corePath B R p).rev (sym s)
    cases D with
    | false => exact t.congr (by simp)
    | true =>
      exact ((Hamilton.singleton (F p) _).join t (by grind [Core,Back])
        (rear (by nofun) rfl rfl)).congr (by grind)
  have q := sz.join px (by grind [Core,Back]) (zSlide D lp)
  have t := q.join (Hamilton.singleton (X l) _) (by grind [Core,Back]) (slide (s lp))
  have u := t.join (Hamilton.singleton (A l) _) (by grind [Core,Back])
    (front (by nofun) rfl rfl)
  exact (u.join (Hamilton.singleton (A p) _) (by grind [Core,Back])
    (slide lp)).congr (by grind [Red,Core])

theorem redSnakes (s : ∀ {i j}, R i j → R j i) (D : Bool)
    (h : Hamilton S R p l) :
    ∀ d ∈ B l, Hamilton (Area S (Red B D)) (Next R) (W l d false) (A p) ∧
      (p ≠ l → Hamilton (Area S (Red B D)) (Next R) (W l d false) (Z D p)) := by
  refine h.inductRows (fun T x z => ∀ d ∈ B z,
    Hamilton (Area T (Red B D)) (Next R) (W z d false) (A x) ∧
      (x ≠ z → Hamilton (Area T (Red B D)) (Next R) (W z d false) (Z D x))) ?_ ?_
  · intro x d hd
    exact ⟨(start B R D hd).path.congr (by grind [Area,Red,Core,Back]),fun n => (n rfl).elim⟩
  · intro x y z T hx e q ih d hd
    have n : x ≠ z := fun a => hx (a.symm ▸ q.ends.2)
    have dis : ∀ v, Area T (Red B D) v → Red B D x v → False := by
      intro v hv hm
      exact hx (redRow B D hm ▸ hv.1)
    have eq : ∀ v, Area T (Red B D) v ∨ Red B D x v ↔
        Area (fun w => w = x ∨ T w) (Red B D) v :=
      fun v => or_comm.trans (redArea B D x T v)
    have ax := ordinary B R D x
    obtain ⟨a,b⟩ := ih d hd
    refine ⟨?_,fun _ => (a.join ax dis (slide (s e))).congr eq⟩
    by_cases m : y = z
    · subst y
      apply (firstTwo B s D hd (s e) n).congr
      intro v
      rw [← eq]
      have sole := q.sole
      have endz := q.ends.1
      grind [Area,Red,Core,Back]
    exact ((b m).join (ax.rev (sym s)) dis (zSlide D (s e))).congr eq

theorem finalRow (R : α → α → Prop) (D : Bool) (hr : B r = []) :
    Marked (Red B D r) (Next R) (Z D r) (A r) (Y r) (X r) := by
  have t : Hamilton (fun v => v = Y r ∨ (D ∧ v = F r)) (Next R)
      (Z D r) (Y r) := by
    cases D with
    | false => exact (Hamilton.singleton (Y r) _).congr (by simp)
    | true =>
      exact ((Hamilton.singleton (F r) _).join (Hamilton.singleton (Y r) _)
        (by grind) (rear (by nofun) rfl rfl)).congr (by grind)
  have u := (Hamilton.singleton (X r) (Next R)).join (Hamilton.singleton (A r) _)
    (by grind) (front (by nofun) rfl rfl)
  exact (t.markJoin u (by grind) (rung (by decide))).congr
    (by simp only [Red,Core,Back,hr,List.not_mem_nil]; grind)

/-- The exceptional two-row listing.  With a changed rear choice the
marked centre edge is in the *first* row, not the terminal row. -/
theorem finalTwo (s : ∀ {i j}, R i j → R j i) (D : Bool)
    (hd : d ∈ B l) (hr : B r = []) (lr : R l r) (ne : l ≠ r) :
    ∃ z, (z = l ∨ z = r) ∧
      Marked (fun v => Red B D l v ∨ Red B D r v ∨ Done r v) (Next R)
        (W l d false) (B1 r) (Y z) (X z) := by
  have endp := donePath R r
  have s0 := backPath B R hd
  have xla := (Hamilton.singleton (X l) (Next R)).join (Hamilton.singleton (A l) _)
    (by grind) (front (by nofun) rfl rfl)
  have xal := xla.join (Hamilton.singleton (A r) _) (by grind) (slide lr)
  cases D with
  | false =>
    refine ⟨r,.inr rfl,?_⟩
    have t := s0.join (Hamilton.singleton (Y l) _) (by grind [Back])
      (rear (by nofun) rfl rfl)
    have y := t.join (Hamilton.singleton (Y r) _) (by grind [Back]) (slide lr)
    have x := (Hamilton.singleton (X r) _).join xal (by grind) (slide (s lr))
    have q := y.markJoin x (by grind [Back]) (rung (by decide))
    exact (q.joinRight endp (by grind [Back,Done])
      (front (by nofun) rfl rfl)).congr
      (by simp only [Red,Core,Back,hr,List.not_mem_nil]; grind)
  | true =>
    refine ⟨l,.inl rfl,?_⟩
    have fl := s0.join (Hamilton.singleton (F l) _) (by grind [Back])
      (rear (by nofun) rfl rfl)
    have fr := fl.join (Hamilton.singleton (F r) _) (by grind [Back]) (slide lr)
    have yr := fr.join (Hamilton.singleton (Y r) _) (by grind [Back])
      (rear (by nofun) rfl rfl)
    have yl := yr.join (Hamilton.singleton (Y l) _) (by grind [Back]) (slide (s lr))
    have x := xal.join (Hamilton.singleton (X r) _) (by grind)
      (front (by nofun) rfl rfl)
    have q := yl.markJoin x (by grind [Back]) (rung (by decide))
    exact (q.joinRight endp (by grind [Back,Done])
      (front (by nofun) rfl rfl)).congr
      (by simp only [Red,Core,Back,hr,List.not_mem_nil]; grind)

theorem redFinish (s : ∀ {i j}, R i j → R j i) (D : Bool)
    (hd : d ∈ B l) (h : Hamilton S R l r) (hr : l ≠ r → B r = []) :
    ∃ z, (z = l ∨ z = r) ∧
      Marked (fun v => Area S (Red B D) v ∨ Done r v) (Next R)
        (W l d false) (B1 r) (Y z) (X z) := by
  by_cases n : l = r
  · subst r
    have e := h.ends.1
    have sole := h.sole
    refine ⟨l,.inl rfl,?_⟩
    exact ((start B R D hd).joinRight (donePath R l) (by grind [Red,Core,Back,Done])
      (front (by nofun) rfl rfl)).congr (by grind [Area,Red,Core,Back])
  have br := hr n
  obtain ⟨p,rp,q⟩ := (h.rev s).uncons (Ne.symm n)
  by_cases eq : p = l
  · subst p
    have sole := q.sole
    have e := h.ends
    obtain ⟨z,zw,g⟩ := finalTwo (l:=l) (r:=r) (R:=R) B s D hd br (s rp) n
    refine ⟨z,zw,g.congr ?_⟩
    have two : ∀ x, S x ↔ x = l ∨ x = r := by grind
    grind [Area,Red,Core,Back]
  have a := (redSnakes B s D q d hd).2 eq
  have m := a.joinMarked (finalRow B R D br) (by grind [Area,Red,Core,Back]) (zSlide D (s rp))
  have e := h.ends.2
  refine ⟨r,.inr rfl,?_⟩
  exact (m.joinRight (donePath R r) (by grind [Area,Red,Core,Back,Done])
    (front (by nofun) rfl rfl)).congr (by grind [Area,Red,Core,Back])

end Pivot.Rim
