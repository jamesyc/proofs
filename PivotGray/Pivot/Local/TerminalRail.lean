module
public import Pivot.Local.TerminalP

/-!
# Terminal paths to a rail at the initial triangle

A mark is an unoriented prescribed edge on a Hamilton path. Closing the
path and opening at the mark gives exactly the two target endpoints.
-/
@[expose] public section
namespace Pivot

variable {α : Type} {S T : α → Prop} {R : α → α → Prop}
    {a b c d x y : α}

def Tagged (S : α → Prop) (R : α → α → Prop) (a b x y : α) : Prop :=
  Marked S R a b x y ∨ Marked S R a b y x

theorem Tagged.congr (h : Tagged S R a b x y) (em : ∀ z, S z ↔ T z) :
    Tagged T R a b x y :=
  h.imp (fun m => m.congr em) (fun m => m.congr em)

theorem Tagged.close (h : Tagged S R a b x y) (sym : ∀ {x y}, R x y → R y x)
    (edge : R b a) : Hamilton S R x y :=
  h.elim (fun m => (m.rotate edge).rev sym) (fun m => m.rotate edge)

theorem Tagged.join (h : Tagged S R a b x y) (p : Hamilton T R c d)
    (ds : ∀ z, S z → T z → False) (edge : R b c) :
    Tagged (fun z => S z ∨ T z) R a d x y :=
  h.imp (fun m => m.joinRight p ds edge) (fun m => m.joinRight p ds edge)

theorem Hamilton.joinTag (h : Hamilton S R a b) (p : Tagged T R c d x y)
    (ds : ∀ z, S z → T z → False) (edge : R b c) :
    Tagged (fun z => S z ∨ T z) R a d x y :=
  p.imp (fun m => h.joinMarked m ds edge) (fun m => h.joinMarked m ds edge)

theorem Tagged.rev (h : Tagged S R a b x y) (sym : ∀ {x y}, R x y → R y x) :
    Tagged S R b a x y :=
  h.elim (fun m => .inr (m.reverse sym)) (fun m => .inl (m.reverse sym))

namespace Corridor
open Letter
variable {O L U : α → Prop} {u : α} {i j k Z : Letter}

theorem markTriangle (a : α) (R : α → α → Prop)
    (ik : i ≠ k) (ij : i ≠ j) (kj : k ≠ j) :
    Marked (fun z : α × Letter => z.1 = a) (StripAdj R) (a,i) (a,j) (a,k) (a,j) := by
  have r := (Hamilton.singleton (a,i) (StripAdj R)).join
    (Hamilton.singleton (a,k) (StripAdj R))
    (fun _ p q => ik (congrArg Prod.snd (p.symm.trans q))) (.inr ⟨rfl,ik⟩)
  refine (r.markJoin (Hamilton.singleton (a,j) (StripAdj R)) ?_ (.inr ⟨rfl,kj⟩)).congr ?_
  · rintro _ (h|h) rfl
    · exact ij (congrArg Prod.snd h.symm)
    · exact kj (congrArg Prod.snd h.symm)
  · rintro ⟨t,b⟩
    simp only [Prod.mk.injEq]
    have tri : b = i ∨ b = k ∨ b = j := by
      cases b <;> cases i <;> cases k <;> cases j <;> simp_all
    grind

theorem tagRails (a : α) (sym : ∀ {x y}, R x y → R y x)
    (hi : Rail i) (hj : Rail j) (ij : i ≠ j) (hz : Rail Z) :
    Tagged (fun z : α × Letter => z.1 = a) (StripAdj R) (a,i) (a,j) (a,P) (a,Z) := by
  have e : Z = i ∨ Z = j := by unfold Rail at *; grind
  rcases e with rfl | rfl
  · exact .inr ((markTriangle a R hj.neP (Ne.symm ij) (Ne.symm hi.neP)).reverse
      (fun h => StripAdj.symmOf sym h))
  · exact .inl (markTriangle a R hi.neP ij (Ne.symm hj.neP))

theorem tagToP (a : α) (R : α → α → Prop) (hi : Rail i) (hz : Rail Z) (iz : i ≠ Z) :
    Tagged (fun z : α × Letter => z.1 = a) (StripAdj R) (a,i) (a,P) (a,P) (a,Z) :=
  .inr (markTriangle a R iz hi.neP hz.neP)

theorem Rail.other (hi : Rail i) : ∃ j, Rail j ∧ i ≠ j := by
  rcases hi with rfl | rfl
  · exact ⟨A,.inr rfl,by decide⟩
  · exact ⟨X,.inl rfl,by decide⟩

/-- Finish an order once the first triangle's mark and two transfer
letters have been chosen. -/
private theorem finishAtTag (h : Band T O R a b c d)
    (keep : α × Letter → Prop) (all0 : ∀ z : α × Letter, z.1 = a → keep z)
    (edge : R a x)
    (tag : Tagged (fun z : α × Letter => z.1 = a) (StripAdj R)
      (a,i) (a,k) (a,P) (a,Z))
    (rest : Hamilton (fun z => (T z.1 ∧ z.1 ≠ a) ∧ keep z) (StripAdj R) (x,k) (b,j))
    (plain : Hamilton (fun z => Plain O z ∧ keep z) (StripAdj R) (c,j) (d,i)) :
    Hamilton (fun z => Cell T O z ∧ keep z) (StripAdj R) (a,P) (a,Z) := by
  have first := tag.join rest (fun _ e z => z.1.2 e) (.inl ⟨edge,rfl⟩)
  have path := first.join plain
    (fun _ z t => h.apart _ (z.elim (fun e => e.symm ▸ h.triangles.ends.1)
      (fun e => e.1.1)) t.1.1) (.inl ⟨h.out,rfl⟩)
  apply (path.close (fun h' => StripAdj.symmOf h.sym h') (.inl ⟨h.close,rfl⟩)).congr
  intro z
  constructor
  · rintro ((e | l) | r)
    · exact ⟨.inl (show T z.1 from e.symm ▸ h.triangles.ends.1),all0 _ e⟩
    · exact ⟨.inl l.1.1,l.2⟩
    · exact ⟨.inr r.1,r.2⟩
  · rintro ⟨l|r,hz⟩
    · by_cases e : z.1 = a
      · exact .inl (.inl e)
      · exact .inl (.inr ⟨⟨l,e⟩,hz⟩)
    · exact .inr ⟨r,hz⟩

theorem Band.terminalRail (h : Band T O R a b c d) (hz : Rail Z) :
    Hamilton (Cell T O) (StripAdj R) (a,P) (a,Z) := by
  obtain ⟨x,edge,tail⟩ := h.triangles.uncons h.distinct
  obtain ⟨i,hi,zi⟩ := hz.other
  obtain ⟨j,hj,q⟩ := ordinarySweep (h.ordinary.rev h.sym) hi
  have p := fullAcross tail (.inr (Ne.symm hj.neP))
  have path := finishAtTag h (fun _ => True) (fun _ _ => trivial) edge
    (tagToP a R hi hz (Ne.symm zi))
    (p.congr (fun _ => ⟨fun t => ⟨t,trivial⟩,And.left⟩))
    ((q.rev (fun f => StripAdj.symmOf h.sym f)).congr
      (fun _ => ⟨fun t => ⟨t,trivial⟩,And.left⟩))
  exact path.congr (fun _ => ⟨And.left,fun t => ⟨t,trivial⟩⟩)

/-- If a triangle is punctured, the transfer on the first triangle
depends only on whether its immediate successor is punctured. -/
theorem Band.terminalTriGap (h : Band T O R a b c d) (hu : T u)
    (au : a ≠ u) (bu : b ≠ u) (hz : Rail Z) :
    Hamilton (Without (Cell T O) u) (StripAdj R) (a,P) (a,Z) := by
  obtain ⟨x,edge,tail⟩ := h.triangles.uncons h.distinct
  have off : ¬ Plain O (u,X) := fun z => h.apart _ hu z.1
  have all0 : ∀ z : α × Letter, z.1 = a → z ≠ (u,X) :=
    fun _ e eq => au (e.symm.trans (congrArg Prod.fst eq))
  obtain ⟨i,k,hi,tag,hk⟩ : ∃ i k, Rail i ∧
      Tagged (fun z : α × Letter => z.1 = a) (StripAdj R)
        (a,i) (a,k) (a,P) (a,Z) ∧
      ((x = u ∧ k = A) ∨ (x ≠ u ∧ k = P)) := by
    by_cases xu : x = u
    · exact ⟨X,A,.inl rfl,tagRails a h.sym (.inl rfl) (.inr rfl) (by decide) hz,
        .inl ⟨xu,rfl⟩⟩
    · obtain ⟨i,hi,zi⟩ := hz.other
      exact ⟨i,P,hi,tagToP a R hi hz (Ne.symm zi),.inr ⟨xu,rfl⟩⟩
  obtain ⟨j,hj,q⟩ := ordinarySweep (h.ordinary.rev h.sym) hi
  obtain ⟨l,hl,r⟩ := triAcross (tail.rev h.sym) ⟨hu,Ne.symm au⟩ bu hj h.sym
  have lk : l = k := by grind
  subst l
  exact finishAtTag h (fun z => z ≠ (u,X)) all0 edge tag
    (r.rev (fun f => StripAdj.symmOf h.sym f))
    (noPuncture (q.rev (fun f => StripAdj.symmOf h.sym f)) off)

/-- Any unpunctured run of two triangles following the first can absorb
both fixed transfers of a punctured ordinary interval. The same proof
works for a single following triangle if those transfers agree. -/
theorem Band.terminalOrdSweep (h : Band T O R a b c d) (hu : O u)
    (hz : Rail Z) (hi : Rail i) (hj : Rail j)
    (plain : Hamilton (Without (Plain O) u) (StripAdj R) (c,j) (d,i))
    (ok : (∃ t, T t ∧ t ≠ a ∧ t ≠ b) ∨ i = j ∨ i ≠ Z) :
    Hamilton (Without (Cell T O) u) (StripAdj R) (a,P) (a,Z) := by
  obtain ⟨x,edge,tail⟩ := h.triangles.uncons h.distinct
  have off : ¬ Full (fun t => T t ∧ t ≠ a) (u,X) := fun z => h.apart _ z.1 hu
  have all0 : ∀ z : α × Letter, z.1 = a → z ≠ (u,X) := by
    intro z e eq
    have au : a = u := e.symm.trans (congrArg Prod.fst eq)
    exact h.apart _ h.triangles.ends.1 (au.symm ▸ hu)
  by_cases iz : i ≠ Z
  · exact finishAtTag h (fun z => z ≠ (u,X)) all0 edge (tagToP a R hi hz iz)
      (noPuncture (fullAcross tail (.inr (Ne.symm hj.neP))) off) plain
  obtain ⟨k,hk,ik⟩ := hi.other
  have ends : x ≠ b ∨ k ≠ j := by
    rcases ok with ⟨t,ht,ta,tb⟩ | eq | ne
    · left
      rintro rfl
      exact tb (tail.sole t ⟨ht,ta⟩)
    · exact .inr (eq ▸ Ne.symm ik)
    · exact (iz ne).elim
  exact finishAtTag h (fun z => z ≠ (u,X)) all0 edge (tagRails a h.sym hi hk ik hz)
    (noPuncture (fullAcross tail ends) off) plain

end Corridor
end Pivot
