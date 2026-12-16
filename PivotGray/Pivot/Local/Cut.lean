module
public import Pivot.Local.Optional

/-!
# Cuts of Hamilton paths and marked transitions

The existence proofs do not install an arbitrary order on the vertex
type: all cuts are made in a witness for the given Hamilton path.
-/

@[expose] public section
namespace Pivot
variable {α β : Type} {S T F : α → Prop} {R : α → α → Prop}
    {u v w p q x y : α}

theorem Steps.boundary {xs ys : List α} (h : Steps R (xs ++ ys))
    (hx : xs.getLast? = some x) (hy : ys.head? = some y) : R x y := by
  obtain ⟨zs, eq⟩ := List.head?_eq_some_iff.mp hy
  subst ys
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    cases xs with
    | nil =>
      have e : a = x := by simpa using hx
      exact e ▸ h.1
    | cons b bs => exact ih (by simpa using hx) h.2

theorem Hamilton.cutBefore (h : Hamilton S R u v) (hw : S w) (ne : u ≠ w) :
    ∃ p, Marked S R u v p w := by
  obtain ⟨xs, nd, em, hs, hd, hl⟩ := h
  obtain ⟨ys, zs, ex⟩ := List.mem_iff_append.mp ((em w).mpr hw)
  subst xs
  have last : (w :: zs).getLast? = some v := by
    rw [List.getLast?_append, List.getLast?_cons] at hl
    simpa [List.getLast?_cons] using hl
  obtain ⟨p, hp⟩ : ∃ p, ys.getLast? = some p := by
    cases ys with
    | nil => exact (ne (by simpa using hd.symm)).elim
    | cons y ys => exact ⟨_, List.getLast?_cons⟩
  have first : ys.head? = some u := by
    cases ys with
    | nil => simp at hp
    | cons _ _ => exact hd
  obtain ⟨n1,n2,ds⟩ := List.nodup_append.mp nd
  exact ⟨p, (fun x => x ∈ ys), (fun x => x ∈ w :: zs),
    ⟨_,n1,fun _ => Iff.rfl,hs.split.1,first,hp⟩,
    ⟨_,n2,fun _ => Iff.rfl,hs.split.2,rfl,last⟩,
    fun _ hy hz => ds _ hy _ hz rfl, fun x => List.mem_append.symm.trans (em x),
    hs.boundary hp rfl⟩

theorem Marked.reverse (h : Marked S R u v p q) (sym : ∀ {x y}, R x y → R y x) :
    Marked S R v u q p := by
  obtain ⟨A,B,L,U,ds,em,e⟩ := h
  exact ⟨B,A,U.rev sym,L.rev sym,fun x hb ha => ds x ha hb,
    fun x => or_comm.trans (em x),sym e⟩

theorem Hamilton.cutAfter (h : Hamilton S R u v) (hw : S w) (ne : w ≠ v)
    (sym : ∀ {x y}, R x y → R y x) : ∃ q, Marked S R u v w q := by
  obtain ⟨q,m⟩ := (h.rev sym).cutBefore hw (Ne.symm ne)
  exact ⟨q,m.reverse sym⟩

theorem Marked.congr (h : Marked S R u v p q) (e : ∀ x, S x ↔ T x) :
    Marked T R u v p q := by
  obtain ⟨A,B,L,U,ds,em,edge⟩ := h
  exact ⟨A,B,L,U,ds,fun x => (em x).trans (e x),edge⟩

theorem Marked.joinRight (h : Marked S R u v p q) (g : Hamilton T R x y)
    (dis : ∀ z, S z → T z → False) (seam : R v x) :
    Marked (fun z => S z ∨ T z) R u y p q := by
  obtain ⟨A,B,L,U,ds,em,edge⟩ := h
  refine ⟨A,_,L,U.join g (fun z hb => dis z ((em z).mp (.inr hb))) seam,
    ?_,?_,edge⟩
  · intro z ha hbt
    exact hbt.elim (ds z ha) (dis z ((em z).mp (.inl ha)))
  · intro z
    change A z ∨ B z ∨ T z ↔ S z ∨ T z
    rw [← em, or_assoc]

theorem Hamilton.joinMarked (h : Hamilton S R u v) (g : Marked T R x y p q)
    (dis : ∀ z, S z → T z → False) (seam : R v x) :
    Marked (fun z => S z ∨ T z) R u y p q := by
  obtain ⟨A,B,L,U,ds,em,edge⟩ := g
  refine ⟨_,B,h.join L (fun z hs ha => dis z hs ((em z).mp (.inl ha))) seam,
    U,?_,?_,edge⟩
  · intro z hsa hb
    exact hsa.elim (fun hs => dis z hs ((em z).mp (.inr hb))) (fun ha => ds z ha hb)
  · intro z
    change (S z ∨ A z) ∨ B z ↔ S z ∨ T z
    rw [← em, or_assoc]

/-- Open a closed traversal at the marked edge. -/
theorem Marked.rotate (h : Marked S R u v p q) (close : R v u) :
    Hamilton S R q p := by
  obtain ⟨A,B,L,U,ds,em,_⟩ := h
  exact (U.join L (fun z hb ha => ds z ha hb) close).congr
    (fun z => or_comm.trans (em z))

/-- A finite path between distinct ends consists of its first vertex and a tail. -/
theorem Hamilton.uncons (h : Hamilton S R u v) (ne : u ≠ v) :
    ∃ w, R u w ∧ Hamilton (fun z => S z ∧ z ≠ u) R w v := by
  obtain ⟨xs,nd,em,hs,hd,hl⟩ := h
  obtain ⟨ys,eq⟩ := List.head?_eq_some_iff.mp hd
  subst xs
  cases ys with
  | nil => exact (ne (by simpa using hl)).elim
  | cons w ws =>
    obtain ⟨nm,nn⟩ := List.nodup_cons.mp nd
    refine ⟨w,hs.1,w :: ws,nn,?_,hs.2,rfl,by simpa using hl⟩
    intro z
    change z ∈ w :: ws ↔ S z ∧ z ≠ u
    rw [← em]
    exact ⟨fun h => ⟨List.mem_cons.mpr (.inr h),fun e => nm (e ▸ h)⟩,
      fun h => (List.mem_cons.mp h.1).resolve_left h.2⟩

theorem Hamilton.sole (h : Hamilton S R u u) : ∀ x, S x → x = u := by
  obtain ⟨xs,nd,em,_,hd,hl⟩ := h
  obtain ⟨ys,eq⟩ := List.head?_eq_some_iff.mp hd
  subst xs
  cases ys with
  | nil => intro x hx; simpa using ((em x).mpr hx)
  | cons y ys =>
    have hv : (y :: ys).getLast? = some u := by simpa using hl
    exact ((List.nodup_cons.mp nd).1 (List.mem_of_getLast? hv)).elim

/-- From one endpoint to any state, without repeated vertices. -/
theorem Hamilton.prefixTo (h : Hamilton S R u v) (hw : S w)
    (sym : ∀ {x y}, R x y → R y x) :
    ∃ T : α → Prop, (∀ x, T x → S x) ∧ Hamilton T R u w := by
  obtain ⟨T,sub,p⟩ := (h.rev sym).tailFrom hw
  exact ⟨T,sub,p.rev sym⟩

/-- A path from each vertex to a common anchor implies a path between
any two vertices. The paths to the anchor may overlap arbitrarily. -/
def PathConnected (S : α → Prop) (R : α → α → Prop) : Prop :=
  ∀ x, S x → ∀ y, S y → ∃ W : α → Prop, (∀ z, W z → S z) ∧ Hamilton W R x y

theorem PathConnected.ofHub (sym : ∀ {x y}, R x y → R y x)
    (hub : ∀ x, S x → ∃ A : α → Prop, (∀ z, A z → S z) ∧ Hamilton A R x u) :
    PathConnected S R := by
  intro x hx y hy
  obtain ⟨A,sa,p⟩ := hub x hx
  obtain ⟨B,sb,q⟩ := hub y hy
  by_cases e : u = y
  · subst y; exact ⟨A,sa,p⟩
  obtain ⟨z,edge,t⟩ := (q.rev sym).uncons e
  obtain ⟨xs,_,em,hs,hd,hl⟩ := p
  obtain ⟨ys,_,em',hs',hd',hl'⟩ := t
  apply simpleOfWalk (hs.join hs' hl hd' edge)
  · cases xs with
    | nil => simp at hd
    | cons _ _ => exact hd
  · rw [List.getLast?_append,hl']; rfl
  · intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact sa w ((em w).mp h)
    · exact sb w ((em' w).mp h).1

end Pivot
