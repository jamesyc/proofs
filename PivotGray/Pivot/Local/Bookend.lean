module
public import Pivot.Local.Cut

/-!
# Strips with a reserved path among the optional vertices

The last row with optional labels can be selected before the path to
reserve is known. The reservation may then visit that row several times.
It is not necessary to assume that the optional path is monotone.
-/
@[expose] public section
namespace Pivot
variable {α β : Type} {S T : α → Prop} {R : α → α → Prop}
    {u v w : α} {X : α → List β} {i j d : β}

/-- Induct on the rows of a Hamilton path, retaining the induced subset
and Hamilton witness for its tail. -/
theorem Hamilton.inductRows (h : Hamilton S R u v)
    (P : (α → Prop) → α → α → Prop)
    (base : ∀ x, P (fun z => z = x) x x)
    (step : ∀ (x y z : α) (T : α → Prop), ¬ T x → R x y → Hamilton T R y z →
      P T y z → P (fun a => a = x ∨ T a) x z) : P S u v := by
  obtain ⟨xs,nd,em,hs,hd,hl⟩ := h
  induction xs generalizing S u with
  | nil => simp at hd
  | cons x xs ih =>
    have ex : x = u := by simpa using hd
    subst u
    have eq : S = fun a => a = x ∨ a ∈ xs :=
      funext (fun a => propext ((em a).symm.trans List.mem_cons))
    subst S
    cases xs with
    | nil =>
      have e : x = v := by simpa using hl
      subst v
      simpa using base x
    | cons y ys =>
      obtain ⟨nm,nn⟩ := List.nodup_cons.mp nd
      have e : (y :: ys).getLast? = some v := by simpa using hl
      exact step x y v _ nm hs.1 ⟨_,nn,fun _ => Iff.rfl,hs.2,rfl,e⟩
        (ih nn (fun _ => Iff.rfl) hs.2 rfl e)

def Sheet (S : α → Prop) (X : α → List β) (z : α × β) : Prop :=
  S z.1 ∧ z.2 ∈ X z.1

def Active (X : α → List β) (i j : β) (x : α) : Prop :=
  ∃ k ∈ X x, k ≠ i ∧ k ≠ j

def Options (S : α → Prop) (X : α → List β) (i j : β) (z : α × β) : Prop :=
  Sheet S X z ∧ z.2 ≠ i ∧ z.2 ≠ j

def HasActive (S : α → Prop) (X : α → List β) (i j : β) : Prop :=
  ∃ x, S x ∧ Active X i j x

theorem Active.swap {x : α} (h : Active X i j x) : Active X j i x := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨k,hk,h.symm⟩

theorem HasActive.swap (h : HasActive S X i j) : HasActive S X j i := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨k,hk,h.swap⟩

theorem Hamilton.pairPerimeter (h : Hamilton S R u v)
    (sym : ∀ {x y}, R x y → R y x) (ne : i ≠ j) :
    Hamilton (fun z : α × β => S z.1 ∧ (z.2 = i ∨ z.2 = j))
      (StripAdj R) (u,i) (u,j) := by
  exact ((h.rail i).join ((h.rev sym).rail j)
    (fun _ a b => ne (a.2.symm.trans b.2)) (.inr ⟨rfl,ne⟩)).congr
      (fun _ => and_or_left.symm)

/-- A spanning path on the complement of an arbitrary reservation, whose
last vertex belongs to the chosen row. -/
def Bookend (S : α → Prop) (R : α → α → Prop) (X : α → List β)
    (i j : β) (u k : α) : Prop :=
  ∀ W : α × β → Prop, (∀ z, W z → z.2 ≠ i ∧ z.2 ≠ j) →
    ∃ b, Hamilton (fun z => Sheet S X z ∧ ¬ W z) (StripAdj R) (u,i) (k,b)

/-- The perimeter case: extra labels occur only in the initial row. -/
theorem Hamilton.firstBookend (h : Hamilton S R u v)
    (sym : ∀ {x y}, R x y → R y x) (ne : i ≠ j)
    (both : ∀ x, S x → i ∈ X x ∧ j ∈ X x)
    (atStart : ∀ x, S x → Active X i j x → x = u) :
    Bookend S R X i j u u := by
  intro W extra
  have p := h.pairPerimeter sym ne
  obtain ⟨Z,_,em⟩ := nodupSelect (X u) (fun b => b ≠ i ∧ b ≠ j ∧ ¬ W (u,b))
  have rest : ∀ z : α × β,
      (S z.1 ∧ (z.2 = i ∨ z.2 = j)) ∨ (z.1 = u ∧ z.2 ∈ Z) ↔
        Sheet S X z ∧ ¬ W z := by
    rintro ⟨x,b⟩
    change (S x ∧ (b = i ∨ b = j)) ∨ (x = u ∧ b ∈ Z) ↔ (S x ∧ b ∈ X x) ∧ ¬ W (x,b)
    rw [em]
    constructor
    · rintro (⟨hx,rfl|rfl⟩ | ⟨rfl,hb,_,_,nw⟩)
      · exact ⟨⟨hx,(both x hx).1⟩,fun hw => (extra _ hw).1 rfl⟩
      · exact ⟨⟨hx,(both x hx).2⟩,fun hw => (extra _ hw).2 rfl⟩
      · exact ⟨⟨h.ends.1,hb⟩,nw⟩
    · rintro ⟨⟨hx,hb⟩,nw⟩
      by_cases bi : b = i
      · exact .inl ⟨hx,.inl bi⟩
      by_cases bj : b = j
      · exact .inl ⟨hx,.inr bj⟩
      have e := atStart x hx ⟨b,hb,bi,bj⟩
      subst x
      exact .inr ⟨rfl,hb,bi,bj,nw⟩
  by_cases hz : ∃ b, b ∈ Z
  · obtain ⟨b,hb⟩ := hz
    obtain ⟨d,_,q⟩ := cliqueFrom Z hb
    refine ⟨d,(p.join (q.atPosition u R) ?_ (.inr ⟨rfl,Ne.symm ((em b).mp hb).2.2.1⟩)).congr rest⟩
    intro z a b
    exact a.2.elim ((em _).mp b.2).2.1 ((em _).mp b.2).2.2.1
  · refine ⟨j,p.congr ?_⟩
    intro z
    rw [← rest]
    exact ⟨.inl,fun h => h.elim id (fun a => (hz ⟨_,a.2⟩).elim)⟩

/-- Choose a row to join a later optional path. This choice is independent of
which extra vertices will be used by that path. -/
theorem Hamilton.bookend (h : Hamilton S R u v)
    (sym : ∀ {x y}, R x y → R y x) (ne : i ≠ j)
    (both : ∀ x, S x → i ∈ X x ∧ j ∈ X x) :
    ∃ k, S k ∧ (HasActive S X i j → Active X i j k) ∧ Bookend S R X i j u k := by
  refine h.inductRows (fun A a b => ∀ p q : β, p ≠ q →
      (∀ x, A x → p ∈ X x ∧ q ∈ X x) →
      ∃ k, A k ∧ (HasActive A X p q → Active X p q k) ∧ Bookend A R X p q a k)
    ?_ ?_ i j ne both
  · intro x p q pq labels
    refine ⟨x,rfl,?_,(Hamilton.singleton x R).firstBookend sym pq labels
      (fun _ e _ => e)⟩
    rintro ⟨y,e,act⟩
    exact e ▸ act
  · intro x y z A nx edge tail ih p q pq labels
    by_cases later : HasActive A X p q
    · obtain ⟨k,hk,ak,bk⟩ := ih q p (Ne.symm pq)
        (fun t ht => (labels t (.inr ht)).symm)
      refine ⟨k,.inr hk,fun _ => (ak later.swap).swap,?_⟩
      intro W extra
      obtain ⟨b,path⟩ := bk W (fun t ht => (extra t ht).symm)
      obtain ⟨Z,_,em⟩ := nodupSelect (X x) (fun b => ¬ W (x,b))
      obtain ⟨hp,hq⟩ := labels x (.inl rfl)
      have first := (clique Z ((em _).mpr ⟨hp,fun hw => (extra _ hw).1 rfl⟩)
        ((em _).mpr ⟨hq,fun hw => (extra _ hw).2 rfl⟩) pq).atPosition x R
      have path' := first.join path (fun _ a b => nx (a.1 ▸ b.1.1)) (.inl ⟨edge,rfl⟩)
      refine ⟨b,path'.congr ?_⟩
      rintro ⟨t,c⟩
      change (t = x ∧ c ∈ Z) ∨ ((A t ∧ c ∈ X t) ∧ ¬ W (t,c)) ↔
        ((t = x ∨ A t) ∧ c ∈ X t) ∧ ¬ W (t,c)
      rw [em]
      by_cases e : t = x <;> simp [e, nx, and_assoc]
    · have one : ∀ t, t = x ∨ A t → Active X p q t → t = x :=
        fun t ht act => ht.elim id (fun ht => (later ⟨t,ht,act⟩).elim)
      have all := (Hamilton.singleton x R).join tail (fun _ e a => nx (e ▸ a)) edge
      refine ⟨x,.inl rfl,?_,all.firstBookend sym pq labels one⟩
      rintro ⟨t,ht,act⟩
      exact (one t ht act) ▸ act

/-- Join the end of a reserved-path complement to its first reserved vertex. -/
theorem Hamilton.linkReservation {k : α} {b : β} {W : α × β → Prop}
    (h : Hamilton (fun z => Sheet S X z ∧ ¬ W z) (StripAdj R) (u,i) (k,b))
    (hw : W (k,d)) : StripAdj R (k,b) (k,d) :=
  .inr ⟨rfl,fun e => h.ends.2.2 (by change b = d at e; rw [e]; exact hw)⟩

/-- An arbitrary prescribed optional endpoint in the initial row. -/
theorem Hamilton.toOption (h : Hamilton S R u v)
    (sym : ∀ {x y}, R x y → R y x) (ne : i ≠ j)
    (both : ∀ x, S x → i ∈ X x ∧ j ∈ X x)
    (conn : PathConnected (Options S X i j) (StripAdj R))
    (target : Options S X i j (u,d)) :
    Hamilton (Sheet S X) (StripAdj R) (u,i) (u,d) := by
  obtain ⟨k,hk,ak,bk⟩ := h.bookend sym ne both
  obtain ⟨c,hc,ci,cj⟩ := ak ⟨u,h.ends.1,d,target.1.2,target.2⟩
  obtain ⟨W,sub,p⟩ := conn (k,c) ⟨⟨hk,hc⟩,ci,cj⟩ (u,d) target
  obtain ⟨b,q⟩ := bk W (fun t ht => (sub t ht).2)
  apply (q.join p (fun _ a => a.2) (q.linkReservation p.ends.1)).congr
  intro z
  exact ⟨fun hz => hz.elim And.left (fun hz => (sub z hz).1),
    fun hz => (Classical.em (W z)).elim Or.inr (fun nw => .inl ⟨hz,nw⟩)⟩

/-- For connectivity of the optional graph, it suffices that the support of every
optional label be linked to one common row by a path in that support. -/
theorem optionsConnected {a : α}
    (sym : ∀ {x y}, R x y → R y x)
    (reach : ∀ x, S x → ∀ k ∈ X x, k ≠ i → k ≠ j →
      ∃ W : α → Prop, (∀ y, W y → S y ∧ k ∈ X y) ∧ Hamilton W R x a) :
    PathConnected (Options S X i j) (StripAdj R) := by
  by_cases h : HasActive S X i j
  · obtain ⟨x,hx,k,hk,ki,kj⟩ := h
    obtain ⟨_,sub,p⟩ := reach x hx k hk ki kj
    have ha : Options S X i j (a,k) := ⟨sub a p.ends.2,ki,kj⟩
    apply PathConnected.ofHub (u := (a,k)) (R := StripAdj R) (fun h => StripAdj.symmOf sym h)
    rintro ⟨y,c⟩ ⟨⟨hy,hc⟩,ci,cj⟩
    obtain ⟨T,st,q⟩ := reach y hy c hc ci cj
    have sub' : ∀ z : α × β, T z.1 ∧ z.2 = c → Options S X i j z := by
      rintro ⟨w,b⟩ ⟨hw,e⟩
      change b = c at e
      subst b
      exact ⟨st w hw,ci,cj⟩
    by_cases e : c = k
    · subst c; exact ⟨_,sub',q.rail k⟩
    have g := (q.rail c).join (Hamilton.singleton (a,k) (StripAdj R))
      (fun _ hz e' => e (hz.2.symm.trans (congrArg Prod.snd e'))) (.inr ⟨rfl,e⟩)
    exact ⟨_,fun z hz => hz.elim (sub' z) (fun he => he.symm ▸ ha),g⟩
  · intro z hz
    exact (h ⟨z.1,hz.1.1,z.2,hz.1.2,hz.2⟩).elim

end Pivot
