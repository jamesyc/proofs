module
public import Pivot.Chain.Trace
public import Pivot.Local.Path

/-!
# Reflected traversal with a prescribed final row

Each nonfinal row may be an arbitrary set of vertices, not necessarily a fibre.
This is needed when an exterior row accepts an excursion from another one.
-/
@[expose] public section
namespace Pivot

namespace Weave
variable {A V : Type} {S : A → Prop} {Q : A → A → Prop} {R : V → V → Prop}
    {first last : A} {F : A → V → Prop} {L E : A → V} {T : V → Prop}

/-- The data required for a reflected concatenation. -/
structure Plan (S : A → Prop) (Q : A → A → Prop) (last : A)
    (F : A → V → Prop) (R : V → V → Prop) (L E : A → V) (T : V → Prop) : Prop where
  disjoint : ∀ i, S i → ∀ j, S j → i ≠ j → ∀ x, F i x → F j x → False
  row : ∀ i, S i → i ≠ last → Hamilton (F i) R (L i) (E i)
  finishL : ∃ z, T z ∧ Hamilton (F last) R (L last) z
  finishE : ∃ z, T z ∧ Hamilton (F last) R (E last) z
  seamL : ∀ i, S i → ∀ j, S j → Q i j → R (L i) (L j)
  seamE : ∀ i, S i → ∀ j, S j → Q i j → R (E i) (E j)

private theorem weaveList (p : Plan S Q last F R L E T)
    (sym : ∀ {x y}, R x y → R y x)
    (xs : List A) (nd : xs.Nodup) (mem : ∀ i, i ∈ xs → S i)
    (st : Steps Q xs) (hd : xs.head? = some first) (tl : xs.getLast? = some last) :
    ∀ b : Bool, ∃ z, T z ∧ Hamilton (fun x => ∃ i, i ∈ xs ∧ F i x)
      R (if b then E first else L first) z := by
  induction xs generalizing first with
  | nil => simp at hd
  | cons i xs ih =>
    have he : i = first := Option.some.inj hd
    subst first
    have si := mem i (by simp)
    intro b
    cases xs with
    | nil =>
      have he : i = last := Option.some.inj tl
      subst i
      cases b
      · obtain ⟨z,hz,hp⟩ := p.finishL
        exact ⟨z,hz,hp.congr (fun x => by simp)⟩
      · obtain ⟨z,hz,hp⟩ := p.finishE
        exact ⟨z,hz,hp.congr (fun x => by simp)⟩
    | cons j ys =>
      obtain ⟨ni,nn⟩ := List.nodup_cons.mp nd
      have tail : (j::ys).getLast? = some last := by simpa using tl
      have hm : ∀ k, k ∈ j::ys → S k := fun k hk => mem k (List.mem_cons_of_mem _ hk)
      have sj := hm j (by simp)
      have ne : i ≠ last := by
        intro h
        subst i
        exact ni (List.mem_of_getLast? tail)
      have left := p.row i si ne
      have hq : Hamilton (F i) R (if b then E i else L i)
          (if !b then E i else L i) := by
        cases b
        · exact left
        · exact left.rev sym
      obtain ⟨z,hz,hp⟩ := ih nn hm st.2 (first := j) rfl tail (!b)
      have disj : ∀ x, F i x → (∃ k, k ∈ j::ys ∧ F k x) → False := by
        rintro x hx ⟨k,hk,hkx⟩
        exact p.disjoint i si k (hm k hk) (fun e => ni (e.symm ▸ hk)) x hx hkx
      have seam : R (if !b then E i else L i) (if !b then E j else L j) := by
        cases b
        · exact p.seamE i si j sj st.1
        · exact p.seamL i si j sj st.1
      refine ⟨z,hz,(hq.join hp disj seam).congr ?_⟩
      intro x
      constructor
      · rintro (h | ⟨k,hk,hkx⟩)
        · exact ⟨i,by simp,h⟩
        · exact ⟨k,List.mem_cons_of_mem _ hk,hkx⟩
      · rintro ⟨k,hk,hkx⟩
        rcases List.mem_cons.mp hk with e | h
        · subst k; exact .inl hkx
        · exact .inr ⟨k,h,hkx⟩

/-- Exact union, adjacency, and no repetition of states. -/
theorem Plan.weave (p : Plan S Q last F R L E T)
    (sym : ∀ {x y}, R x y → R y x) (h : Hamilton S Q first last) :
    ∃ z, T z ∧ Hamilton (fun x => ∃ i, S i ∧ F i x) R (L first) z := by
  obtain ⟨xs,nd,mem,st,hd,tl⟩ := h
  obtain ⟨z,hz,hp⟩ := weaveList p sym xs nd (fun i hi => (mem i).mp hi) st hd tl false
  exact ⟨z,hz,hp.congr (fun x => by simp only [mem])⟩

theorem Plan.weave_to {z : V} (p : Plan S Q last F R L E (fun x => x = z))
    (sym : ∀ {x y}, R x y → R y x) (h : Hamilton S Q first last) :
    Hamilton (fun x => ∃ i, S i ∧ F i x) R (L first) z := by
  obtain ⟨w,hw,hp⟩ := p.weave sym h
  cases hw
  exact hp

end Weave

namespace Split
variable {A B V : Type} (D : Split A B V)

def row (F : (B → Nat) → (A → Nat) → Prop) (y : B → Nat) (v : V → Nat) : Prop :=
  ∃ x, F y x ∧ D.paste x y = v

theorem row_path {F : (B → Nat) → (A → Nat) → Prop}
    {y : B → Nat} {x z : A → Nat} (h : Hamilton (F y) Flip x z) :
    Hamilton (D.row F y) Flip (D.paste x y) (D.paste z y) := by
  exact h.map (fun a => D.paste a y)
    (fun _ _ _ _ eq => (D.paste_inj eq).1)
    (fun _ _ _ _ edge => D.flip_lo y edge) (fun _ => Iff.rfl)

/-- A special case in which the rows have not exchanged any vertices. -/
theorem weave {S : (B → Nat) → Prop} {F : (B → Nat) → (A → Nat) → Prop}
    {T : (A → Nat) → Prop} {l r : A → Nat} {s t : B → Nat}
    (h : Hamilton S Flip s t)
    (paths : ∀ y, S y → y ≠ t → Hamilton (F y) Flip l r)
    (lastL : ∃ w, T w ∧ Hamilton (F t) Flip l w)
    (lastR : ∃ w, T w ∧ Hamilton (F t) Flip r w) :
    ∃ w, T w ∧ Hamilton (fun x => ∃ i, S i ∧ D.row F i x) Flip (D.paste l s) (D.paste w t) := by
  have plan : Weave.Plan S Flip t (D.row F) Flip
      (D.paste l) (D.paste r) (fun z => ∃ w, T w ∧ z = D.paste w t) := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rintro i _ j _ ne _ ⟨a,_,rfl⟩ ⟨b,_,e⟩
      exact ne (D.paste_inj e).2.symm
    · exact fun i hi he => D.row_path (paths i hi he)
    · obtain ⟨w,hw,hp⟩ := lastL
      exact ⟨_,⟨w,hw,rfl⟩,D.row_path hp⟩
    · obtain ⟨w,hw,hp⟩ := lastR
      exact ⟨_,⟨w,hw,rfl⟩,D.row_path hp⟩
    · exact fun _ _ _ _ edge => D.flip_hi l edge
    · exact fun _ _ _ _ edge => D.flip_hi r edge
  obtain ⟨_,⟨w,hw,rfl⟩,hp⟩ := plan.weave Flip.symm h
  exact ⟨w,hw,hp⟩

end Split
end Pivot
