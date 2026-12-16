module
public import Pivot.Local.RailMark

/-!
# Independent endpoint choices in the marked parity lemma

In the optional-vertex case of Lemma 2.1 the two prescribed rail
labels need not agree. Separate the specified option from another
active row. A reserved path of options joins the pieces; this lets
us choose the initial rail of each piece independently.
-/
@[expose] public section
namespace Pivot
variable {α β : Type} {S L U : α → Prop} {R : α → α → Prop}
    {u v p x y : α} {X : α → List β} {i j l r d : β}

private theorem markAcrossCut (left : Hamilton L R u p) (right : Hamilton U R x v)
    (ds : ∀ z, L z → U z → False) (em : ∀ z, L z ∨ U z ↔ S z)
    (sym : ∀ {s t}, R s t → R t s) (ne : i ≠ j)
    (both : ∀ z, S z → i ∈ X z ∧ j ∈ X z)
    (conn : PathConnected (Options S X i j) (StripAdj R))
    (hx : Options S X i j (x,d)) (ly : L y) (ay : Active X i j y)
    (hl : l = i ∨ l = j) (hr : r = i ∨ r = j) :
    ∃ a, (a = i ∨ a = j) ∧ Marked (Sheet S X) (StripAdj R) (u,l) (v,r) (x,d) (x,a) := by
  classical
  have labels : ∀ t, L t → i ∈ X t ∧ j ∈ X t :=
    fun t ht => both t ((em _).mp (.inl ht))
  obtain ⟨k,hk,ak,reserve⟩ : ∃ k, L k ∧ Active X i j k ∧
      ∀ W : α × β → Prop, (∀ z, W z → z.2 ≠ i ∧ z.2 ≠ j) →
        ∃ b, Hamilton (fun z => Sheet L X z ∧ ¬ W z) (StripAdj R) (u,l) (k,b) := by
    rcases hl with rfl | rfl
    · obtain ⟨k,hk,ak,bk⟩ := left.bookend sym ne labels
      exact ⟨k,hk,ak ⟨y,ly,ay⟩,bk⟩
    · obtain ⟨k,hk,ak,bk⟩ := left.bookend sym (Ne.symm ne) (fun t ht => (labels t ht).symm)
      exact ⟨k,hk,(ak ⟨y,ly,ay.swap⟩).swap,fun W sub => bk W (fun z hz => (sub z hz).symm)⟩
  obtain ⟨c,hc,ci,cj⟩ := ak
  obtain ⟨W,sub,g⟩ := conn (k,c) ⟨⟨(em k).mp (.inl hk),hc⟩,ci,cj⟩ (x,d) hx
  obtain ⟨_,first⟩ := reserve W (fun t ht => (sub t ht).2)
  let Y := fun t => (X t).filter (fun e => decide (¬ W (t,e)))
  have mem : ∀ t e, e ∈ Y t ↔ e ∈ X t ∧ ¬ W (t,e) := by
    intro t e
    simp [Y]
  have rails : ∀ t, U t → i ∈ Y t ∧ j ∈ Y t := by
    intro t ht
    have m := both t ((em t).mp (.inr ht))
    exact ⟨(mem _ _).mpr ⟨m.1,fun hw => (sub _ hw).2.1 rfl⟩,
      (mem _ _).mpr ⟨m.2,fun hw => (sub _ hw).2.2 rfl⟩⟩
  obtain ⟨e,he,last⟩ : ∃ e, (e = i ∨ e = j) ∧
      Hamilton (Sheet U Y) (StripAdj R) (v,r) (x,e) := by
    rcases hr with rfl | rfl
    · exact (right.rev sym).flexibleSnake Y ne rails
    · obtain ⟨e,he,last⟩ := (right.rev sym).flexibleSnake Y (Ne.symm ne)
        (fun t ht => (rails t ht).symm)
      exact ⟨e,he.symm,last⟩
  have rest : Hamilton (fun z => Sheet U X z ∧ ¬ W z) (StripAdj R) (v,r) (x,e) := by
    apply last.congr
    rintro ⟨t,w⟩
    simp only [Sheet,mem,and_assoc]
  have ss : ∀ {p q : α × β}, StripAdj R p q → StripAdj R q p :=
    fun h => StripAdj.symmOf sym h
  have lead := first.join g (fun _ a => a.2) (first.linkReservation g.ends.1)
  have m := lead.markJoin (rest.rev ss)
    (fun t h hz => h.elim (fun a => ds _ a.1.1 hz.1.1) hz.2)
    (ss (rest.linkReservation g.ends.2))
  refine ⟨e,he,m.congr ?_⟩
  intro z
  constructor
  · rintro ((t|t)|t)
    · exact ⟨(em _).mp (.inl t.1.1),t.1.2⟩
    · exact (sub _ t).1
    · exact ⟨(em _).mp (.inr t.1.1),t.1.2⟩
  · intro hz
    by_cases w : W z
    · exact .inl (.inr w)
    rcases (em _).mpr hz.1 with h|h
    · exact .inl (.inl ⟨⟨h,hz.2⟩,w⟩)
    · exact .inr ⟨⟨h,hz.2⟩,w⟩

/-- Lemma 2.1, optional vertices. Mark the adjacency between a specified
option and a universal label. Both endpoint labels are prescribed. -/
theorem Hamilton.markRailsBetween (h : Hamilton S R u v)
    (sym : ∀ {s t}, R s t → R t s) (ne : i ≠ j)
    (both : ∀ t, S t → i ∈ X t ∧ j ∈ X t)
    (conn : PathConnected (Options S X i j) (StripAdj R))
    (hx : Options S X i j (x,d)) (hy : S y) (xy : x ≠ y) (ay : Active X i j y)
    (hl : l = i ∨ l = j) (hr : r = i ∨ r = j) :
    ∃ a, (a = i ∨ a = j) ∧ Tagged (Sheet S X) (StripAdj R) (u,l) (v,r) (x,a) (x,d) := by
  obtain ⟨a,b,p,L,U,orient,left,right,ds,em,ly,_⟩ :=
    h.separate hy hx.1.1 (Ne.symm xy) sym
  rcases orient with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨e,he,m⟩ := markAcrossCut left right ds em sym ne both conn hx ly ay hl hr
    exact ⟨e,he,.inr m⟩
  · obtain ⟨e,he,m⟩ := markAcrossCut left right ds em sym ne both conn hx ly ay hr hl
    exact ⟨e,he,.inl (m.reverse (fun s => StripAdj.symmOf sym s))⟩

end Pivot
