module
public import Pivot.Local.Puncture

/-!
# Terminal paths between two P-copies

The starting position is the first triangle. A puncture can occur
strictly inside either triangular subinterval or on the ordinary run.
-/

@[expose] public section
namespace Pivot.Corridor
open Letter
variable {α : Type} {R : α → α → Prop} {T O L U : α → Prop}
    {a b c d u y p : α} {i j : Letter}

theorem noPuncture {W : α × Letter → Prop} {s t : α × Letter}
    (path : Hamilton W (StripAdj R) s t) (away : ¬ W (u,X)) :
    Hamilton (Without W u) (StripAdj R) s t :=
  path.congr (fun _ => ⟨fun hz => ⟨hz,fun e => away (e ▸ hz)⟩,And.left⟩)

private theorem viaOrdinary (h : Band T O R a b c d)
    (ds : ∀ z, L z → U z → False) (em : ∀ z, L z ∨ U z ↔ T z)
    (keep : α × Letter → Prop)
    (first : Hamilton (fun z => Full L z ∧ keep z) (StripAdj R) (a,P) (a,i))
    (mid : Hamilton (fun z => Plain O z ∧ keep z) (StripAdj R) (d,i) (c,j))
    (last : Hamilton (fun z => Full U z ∧ keep z) (StripAdj R) (b,j) (y,P)) :
    Hamilton (fun z => Cell T O z ∧ keep z) (StripAdj R) (a,P) (y,P) := by
  have lead := first.join mid
    (fun _ l r => h.apart _ ((em _).mp (.inl l.1)) r.1.1) (.inl ⟨h.sym h.close,rfl⟩)
  refine (lead.join last ?_ (.inl ⟨h.sym h.out,rfl⟩)).congr ?_
  · intro z hz hu
    exact hz.elim (fun l => ds _ l.1 hu.1)
      (fun o => h.apart _ ((em _).mp (.inr hu.1)) o.1.1)
  · intro z
    change ((L z.1 ∧ keep z) ∨ (Plain O z ∧ keep z)) ∨ (U z.1 ∧ keep z) ↔
      (T z.1 ∨ Plain O z) ∧ keep z
    rw [← em]
    grind

theorem Band.terminalP (h : Band T O R a b c d)
    (hy : T y) (ay : a ≠ y) :
    Hamilton (Cell T O) (StripAdj R) (a,P) (y,P) := by
  obtain ⟨_,L,U,left,right,ds,em,_⟩ := h.triangles.cutBefore hy ay
  obtain ⟨j,hj,mid⟩ := ordinarySweep (h.ordinary.rev h.sym) (.inl rfl)
  have first := fullReturn (i := P) (j := X) left h.sym (by decide)
  have last := fullAcross (right.rev h.sym) (.inr hj.neP)
  have path := viaOrdinary h ds em (fun _ => True)
    (first.congr (fun _ => ⟨fun p => ⟨p,trivial⟩,And.left⟩)) (mid.congr (fun _ => ⟨fun p => ⟨p,trivial⟩,And.left⟩))
    (last.congr (fun _ => ⟨fun p => ⟨p,trivial⟩,And.left⟩))
  exact path.congr (fun _ => ⟨And.left,fun p => ⟨p,trivial⟩⟩)

theorem Band.terminalPGap (h : Band T O R a b c d)
    (hy : T y) (ay : a ≠ y) (au : a ≠ u) (bu : b ≠ u) (yu : y ≠ u) :
    Hamilton (Without (Cell T O) u) (StripAdj R) (a,P) (y,P) := by
  obtain ⟨_,L,U,left,right,ds,em,_⟩ := h.triangles.cutBefore hy ay
  by_cases tri : T u
  · have off : ¬ Plain O (u,X) := fun ho => h.apart _ tri ho.1
    obtain ⟨j,hj,mid⟩ := ordinarySweep (h.ordinary.rev h.sym) (.inl rfl)
    rcases (em u).mpr tri with lu | uu
    · exact viaOrdinary h ds em (fun z => z ≠ (u,X))
        (triReturn left lu au h.sym (.inl rfl)) (noPuncture mid off)
        (noPuncture (fullAcross (right.rev h.sym) (.inr hj.neP)) (ds _ lu))
    · obtain ⟨k,hk,path⟩ := triAcross (right.rev h.sym) uu bu hj h.sym
      have ep : k = P := (hk.resolve_left (fun e => yu e.1)).2
      subst k
      exact viaOrdinary h ds em (fun z => z ≠ (u,X))
        (noPuncture (fullReturn (i := P) (j := X) left h.sym (by decide))
          (fun hl => ds _ hl uu)) (noPuncture mid off) path
  by_cases ord : O u
  · obtain ⟨i,j,hi,hj,mid⟩ := ordinaryGap (h.ordinary.rev h.sym) ord h.sym
    exact viaOrdinary h ds em (fun z => z ≠ (u,X))
      (noPuncture (fullReturn left h.sym (Ne.symm hi.neP)) (fun l => tri ((em _).mp (.inl l))))
      mid (noPuncture (fullAcross (right.rev h.sym) (.inr hj.neP))
        (fun r => tri ((em _).mp (.inr r))))
  exact noPuncture (h.terminalP hy ay) (fun z => z.elim tri (fun o => ord o.1))

end Pivot.Corridor
