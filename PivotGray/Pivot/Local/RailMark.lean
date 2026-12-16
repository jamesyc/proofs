module
public import Pivot.Local.TerminalRail

/-!
# A prescribed optional edge in a two-rail path

Cut at the row carrying the specified optional point. Reserve a path
through the optional graph from a bookend of one segment to that point.
The other segment is an ordinary snake, including all unreserved options.
-/

@[expose] public section
namespace Pivot
variable {α β : Type} {S : α → Prop} {R : α → α → Prop}
    {u v : α} {X : α → List β} {i j : β}

theorem Hamilton.markRails (h : Hamilton S R u v)
    (sym : ∀ {x y}, R x y → R y x) (ne : i ≠ j)
    (both : ∀ x, S x → i ∈ X x ∧ j ∈ X x)
    (conn : PathConnected (Options S X i j) (StripAdj R))
    {x y : α} {d : β} (hx : Options S X i j (x,d)) (hy : S y)
    (xy : x ≠ y) (ay : Active X i j y) :
    ∃ a, (a = i ∨ a = j) ∧ Tagged (Sheet S X) (StripAdj R) (u,i) (v,i) (x,a) (x,d) := by
  classical
  obtain ⟨a,b,p,L,U,orient,left,right,ds,em,ly,_⟩ :=
    h.separate hy hx.1.1 (Ne.symm xy) sym
  obtain ⟨k,hk,ak,bk⟩ := left.bookend sym ne (fun t ht => both t ((em _).mp (.inl ht)))
  obtain ⟨c,hc,ci,cj⟩ := ak ⟨y,ly,ay⟩
  obtain ⟨W,sub,g⟩ := conn (k,c) ⟨⟨(em k).mp (.inl hk),hc⟩,ci,cj⟩ (x,d) hx
  obtain ⟨_,first⟩ := bk W (fun t ht => (sub t ht).2)
  let Y := fun t => (X t).filter (fun e => decide (¬ W (t,e)))
  have mem : ∀ t e, e ∈ Y t ↔ e ∈ X t ∧ ¬ W (t,e) := by
    intro t e
    simp [Y]
  have rails : ∀ t, U t → i ∈ Y t ∧ j ∈ Y t := by
    intro t ht
    have m := both t ((em t).mp (.inr ht))
    exact ⟨(mem _ _).mpr ⟨m.1,fun hw => (sub _ hw).2.1 rfl⟩,
      (mem _ _).mpr ⟨m.2,fun hw => (sub _ hw).2.2 rfl⟩⟩
  obtain ⟨e,he,last⟩ := (right.rev sym).flexibleSnake Y ne rails
  have rest : Hamilton (fun z => Sheet U X z ∧ ¬ W z) (StripAdj R) (b,i) (x,e) := by
    apply last.congr
    rintro ⟨t,w⟩
    simp only [Sheet,mem,and_assoc]
  have ss : ∀ {p q : α × β}, StripAdj R p q → StripAdj R q p :=
    fun h => StripAdj.symmOf sym h
  have lead := first.join g (fun _ a => a.2) (first.linkReservation g.ends.1)
  have m := lead.markJoin (rest.rev ss)
    (fun t h hz => h.elim (fun a => ds _ a.1.1 hz.1.1) hz.2)
    (ss (rest.linkReservation g.ends.2))
  have path : Marked (Sheet S X) (StripAdj R) (a,i) (b,i) (x,d) (x,e) := by
    apply m.congr
    intro z
    constructor
    · rintro ((p|p)|p)
      · exact ⟨(em _).mp (.inl p.1.1),p.1.2⟩
      · exact (sub _ p).1
      · exact ⟨(em _).mp (.inr p.1.1),p.1.2⟩
    · intro hz
      by_cases w : W z
      · exact .inl (.inr w)
      rcases (em _).mpr hz.1 with l|r
      · exact .inl (.inl ⟨⟨l,hz.2⟩,w⟩)
      · exact .inr ⟨⟨r,hz.2⟩,w⟩
  refine ⟨e,he,?_⟩
  rcases orient with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inr path
  · exact .inl (path.reverse ss)

end Pivot

