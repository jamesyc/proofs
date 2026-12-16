module
public import Pivot.Local.Strip

/-!
# The two-layer parity correction

Given a Hamilton path of an undirected nonbipartite graph, one may
prescribe both layer labels of its ends in the two-layer product.
The proof constructs an alternating coloring of the original path.
An edge violating that coloring replaces part of the ordinary snake
by a perimeter which reverses the label at the join.
-/

@[expose] public section
namespace Pivot

variable {α β : Type} {S : α → Prop} {R : α → α → Prop}
    {u v a b : α} {i j : Bool}

theorem Steps.split {xs ys : List α} (h : Steps R (xs ++ ys)) :
    Steps R xs ∧ Steps R ys := by
  induction xs with
  | nil => exact ⟨trivial, h⟩
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => exact ⟨trivial, trivial⟩
      | cons y ys => exact ⟨trivial, h.2⟩
    | cons y ys =>
      obtain ⟨hl, hr⟩ := ih h.2
      exact ⟨⟨h.1, hl⟩, hr⟩

theorem Hamilton.rail (h : Hamilton S R u v) (b : β) :
    Hamilton (fun z : α × β => S z.1 ∧ z.2 = b) (StripAdj R) (u,b) (v,b) := by
  apply h.map (fun x => (x,b))
  · intro x _ y _ e; exact congrArg Prod.fst e
  · intro x _ y _ xy; exact .inl ⟨xy, rfl⟩
  · rintro ⟨x,y⟩
    exact ⟨fun h => ⟨x, h.1, Prod.ext rfl h.2.symm⟩,
      by rintro ⟨w, hw, e⟩; cases e; exact ⟨hw, rfl⟩⟩

theorem Hamilton.perimeter (h : Hamilton S R u v) (sym : ∀ {x y}, R x y → R y x)
    (i : Bool) :
    Hamilton (fun z : α × Bool => S z.1) (StripAdj R) (u,i) (u,!i) := by
  have p := h.rail i
  have q := (h.rev sym).rail (!i)
  have dis : ∀ z : α × Bool, S z.1 ∧ z.2 = i → S z.1 ∧ z.2 = (!i) → False := by
    intro _ zi zn; exact Bool.not_eq_self i |>.mp (zn.2.symm.trans zi.2)
  apply (p.join q dis (.inr ⟨rfl, by simp⟩)).congr
  rintro ⟨x,b⟩
  cases b <;> cases i <;> simp

private theorem rung (R : α → α → Prop) (x : α) (i : Bool) :
    Hamilton (fun z : α × Bool => z.1 = x) (StripAdj R) (x,i) (x,!i) := by
  apply ((Hamilton.singleton (x,i) (StripAdj R)).join
    (Hamilton.singleton (x,!i) (StripAdj R))
    (by rintro _ rfl h; simp at h) (.inr ⟨rfl, by simp⟩)).congr
  rintro ⟨y,b⟩
  cases b <;> cases i <;> simp

/-- Alternating color for a path with prescribed last color. -/
theorem alternateColor {xs : List α} (nd : xs.Nodup) (hl : xs.getLast? = some v)
    (j : Bool) : ∃ c : α → Bool, c v = j ∧ Steps (fun a b => c a ≠ c b) xs := by
  classical
  induction xs with
  | nil => simp at hl
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨fun _ => j, rfl, trivial⟩
    | cons y ys =>
      obtain ⟨nm, nn⟩ := List.nodup_cons.mp nd
      have last : (y :: ys).getLast? = some v := by simpa using hl
      obtain ⟨c, cv, hc⟩ := ih nn last
      let c' : α → Bool := fun w => if w = x then !c y else c w
      have eq : ∀ w ∈ y :: ys, c' w = c w := by
        intro w hw
        have ne : w ≠ x := fun h => nm (h ▸ hw)
        simp [c', ne]
      have vm : v ∈ y :: ys := by
        obtain ⟨ws, ew⟩ := List.getLast?_eq_some_iff.mp last
        rw [ew]; simp
      refine ⟨c', (eq v vm).trans cv, ?_, ?_⟩
      · change c' x ≠ c' y
        rw [eq y (by simp)]; simp [c']
      · exact hc.monoOn (fun a ha b hb ne => by rw [eq a ha, eq b hb]; exact ne)

private theorem addFirstRung {x y : α} {ys : List α}
    (nm : x ∉ ys) (link : R x y)
    (p : Hamilton (fun z : α × Bool => z.1 ∈ ys) (StripAdj R) (y,!i) (v,j)) :
    Hamilton (fun z : α × Bool => z.1 ∈ x :: ys) (StripAdj R) (x,i) (v,j) := by
  have dis : ∀ z : α × Bool, z.1 = x → z.1 ∈ ys → False :=
    fun _ e h => nm (e ▸ h)
  apply ((rung R x i).join p dis (.inl ⟨link, rfl⟩)).congr
  intro z
  exact List.mem_cons.symm

/-- The path with no parity correction. -/
theorem ladderSnake {xs : List α} (nd : xs.Nodup) (s : Steps R xs)
    (hd : xs.head? = some u) (hl : xs.getLast? = some v)
    (c : α → Bool) (hc : Steps (fun a b => c a ≠ c b) xs) :
    Hamilton (fun z : α × Bool => z.1 ∈ xs) (StripAdj R) (u,c u) (v,!c v) := by
  induction xs generalizing u with
  | nil => simp at hd
  | cons x xs ih =>
    have e : x = u := by simpa using hd
    subst u
    cases xs with
    | nil =>
      have e : x = v := by simpa using hl
      subst v
      exact (rung R x (c x)).congr (by simp)
    | cons y ys =>
      obtain ⟨nm, nn⟩ := List.nodup_cons.mp nd
      have p := ih nn s.2 (u := y) rfl (by simpa using hl) hc.2
      have ey : c y = !c x := Bool.eq_not_of_ne (Ne.symm hc.1)
      rw [ey] at p
      exact addFirstRung nm s.1 p

private theorem correctFromFirst {xs : List α} (nd : (u :: xs).Nodup)
    (s : Steps R (u :: xs)) (hl : (u :: xs).getLast? = some v)
    (c : α → Bool) (hc : Steps (fun a b => c a ≠ c b) (u :: xs))
    (sym : ∀ {x y}, R x y → R y x)
    (hb : b ∈ xs) (link : R u b) (same : c u = c b) :
    Hamilton (fun z : α × Bool => z.1 ∈ u :: xs) (StripAdj R) (u,!c u) (v,!c v) := by
  obtain ⟨as, bs, eq⟩ := List.mem_iff_append.mp hb
  subst xs
  change ((u :: as) ++ b :: bs).Nodup at nd
  change Steps R ((u :: as) ++ b :: bs) at s
  change Steps _ ((u :: as) ++ b :: bs) at hc
  obtain ⟨n1, n2, dis⟩ := List.nodup_append.mp nd
  have last : (b :: bs).getLast? = some v := by
    change ((u :: as) ++ b :: bs).getLast? = some v at hl
    rw [List.getLast?_append, List.getLast?_cons] at hl
    simpa [List.getLast?_cons] using hl
  obtain ⟨w, hw⟩ : ∃ w, (u :: as).getLast? = some w :=
    ⟨_, List.getLast?_cons⟩
  have p : Hamilton (fun x => x ∈ u :: as) R u w :=
    ⟨_, n1, fun _ => Iff.rfl, s.split.1, rfl, hw⟩
  have q := ladderSnake n2 s.split.2 (u := b) rfl last c hc.split.2
  have e : StripAdj R (u,!!c u) (b,c b) := .inl ⟨link, by simpa⟩
  have r := (p.perimeter sym (!c u)).join q
    (fun z hz hq => dis _ hz _ hq rfl) e
  exact r.congr (fun _ => List.mem_append.symm)

/-- Correct the snake at a chord with equally colored ends. -/
theorem ladderChord {xs : List α} (nd : xs.Nodup) (s : Steps R xs)
    (hd : xs.head? = some u) (hl : xs.getLast? = some v)
    (c : α → Bool) (hc : Steps (fun a b => c a ≠ c b) xs)
    (sym : ∀ {x y}, R x y → R y x)
    (ha : a ∈ xs) (hb : b ∈ xs) (diff : a ≠ b) (link : R a b) (same : c a = c b) :
    Hamilton (fun z : α × Bool => z.1 ∈ xs) (StripAdj R) (u,!c u) (v,!c v) := by
  induction xs generalizing u with
  | nil => simp at hd
  | cons x xs ih =>
    have e : x = u := by simpa using hd
    subst u
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm diff)
      exact correctFromFirst nd s hl c hc sym hb' link same
    rcases List.mem_cons.mp hb with rfl | hb
    · exact correctFromFirst nd s hl c hc sym ha' (sym link) same.symm
    cases xs with
    | nil => simp at ha'
    | cons y ys =>
      obtain ⟨nm, nn⟩ := List.nodup_cons.mp nd
      have p := ih nn s.2 (u := y) rfl (by simpa using hl) hc.2 ha' hb
      apply addFirstRung nm s.1
      have he : (!c y) = c x := (Bool.eq_not_of_ne hc.1).symm
      rw [he] at p
      simpa using p

/-- A loopless obstruction to every bipartition. -/
def OddEdge (S : α → Prop) (R : α → α → Prop) : Prop :=
  ∀ c : α → Bool, ∃ x y, S x ∧ S y ∧ x ≠ y ∧ R x y ∧ c x = c y

theorem OddEdge.ofTriangle {x y z : α} (hx : S x) (hy : S y) (hz : S z)
    (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) (e : R x y) (f : R y z) (g : R x z) :
    OddEdge S R := by
  intro c
  by_cases h : c x = c y
  · exact ⟨x,y,hx,hy,xy,e,h⟩
  by_cases k : c y = c z
  · exact ⟨y,z,hy,hz,yz,f,k⟩
  exact ⟨x,z,hx,hz,xz,g,by rw [Bool.eq_not_of_ne h, Bool.eq_not_of_ne k]; simp⟩

/-- Layer correction, with both endpoint labels specified. -/
theorem Hamilton.doubleCorrect (h : Hamilton S R u v) (sym : ∀ {x y}, R x y → R y x)
    (nonbip : OddEdge S R) (i j : Bool) :
    Hamilton (fun z : α × Bool => S z.1) (StripAdj R) (u,i) (v,j) := by
  obtain ⟨xs, nd, mem, s, hd, hl⟩ := h
  obtain ⟨c, cv, hc⟩ := alternateColor nd hl (!j)
  by_cases eq : i = c u
  · have p := ladderSnake nd s hd hl c hc
    rw [cv, Bool.not_not, ← eq] at p
    exact p.congr (fun z => mem z.1)
  · obtain ⟨a,b,ha,hb,diff,link,same⟩ := nonbip c
    have p := ladderChord nd s hd hl c hc sym ((mem _).mpr ha) ((mem _).mpr hb) diff link same
    rw [cv, Bool.not_not, ← Bool.eq_not_of_ne eq] at p
    exact p.congr (fun z => mem z.1)

end Pivot
