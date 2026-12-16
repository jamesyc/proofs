module
public import Pivot.Local.Optional

/-!
# Pairing the A defects

Read the auxiliary order backwards. Each unprocessed defective row
takes its predecessor. That predecessor is either a defect with the
same label or the host of a single request for this label.
-/
@[expose] public section
namespace Pivot
namespace Defects
variable {Y : Type}

/-- An oriented matching. Only the first endpoint must be defective;
the second may be a regular host. -/
structure Pairing (S D : Y → Prop) (Q M : Y → Y → Prop) : Prop where
  edge : ∀ d g, M d g → S d ∧ S g ∧ D d ∧ Q d g ∧ d ≠ g
  functional : ∀ d g h, M d g → M d h → g = h
  injective : ∀ d e g, M d g → M e g → d = e
  separate : ∀ d g h, M d g → M g h → False
  cover : ∀ d, S d → D d → (∃ g, M d g) ∨ ∃ e, M e d

variable {S D : Y → Prop} {Q M : Y → Y → Prop}

theorem Pairing.congr (p : Pairing S D Q M) {T : Y → Prop} (eq : ∀ d, S d ↔ T d) :
    Pairing T D Q M := by
  have : S = T := funext fun d => propext (eq d)
  exact this ▸ p

theorem Pairing.skip (p : Pairing S D Q M) {y : Y} (hy : ¬ D y) :
    Pairing (fun z => z = y ∨ S z) D Q M := by
  refine ⟨?_,p.functional,p.injective,p.separate,?_⟩
  · intro d g m
    obtain ⟨a,b,c⟩ := p.edge d g m
    exact ⟨.inr a,.inr b,c⟩
  · rintro d (rfl | hd) h
    · exact (hy h).elim
    · exact p.cover d hd h

theorem Pairing.add (p : Pairing S D Q M) {x y : Y}
    (hx : D x) (q : Q x y) (ne : x ≠ y) (nx : ¬ S x) (ny : ¬ S y) :
    Pairing (fun z => z = x ∨ z = y ∨ S z) D Q
      (fun d g => (d = x ∧ g = y) ∨ M d g) := by
  constructor
  · rintro d g (⟨rfl,rfl⟩ | m)
    · exact ⟨.inl rfl,.inr (.inl rfl),hx,q,ne⟩
    · obtain ⟨a,b,c⟩ := p.edge d g m
      exact ⟨.inr (.inr a),.inr (.inr b),c⟩
  · rintro d g h (⟨ex,ey⟩ | a) (⟨fx,fy⟩ | b)
    · exact ey.trans fy.symm
    · exact (nx (ex ▸ (p.edge _ _ b).1)).elim
    · exact (nx (fx ▸ (p.edge _ _ a).1)).elim
    · exact p.functional d g h a b
  · rintro d e g (⟨ex,ey⟩ | a) (⟨fx,fy⟩ | b)
    · exact ex.trans fx.symm
    · exact (ny (ey ▸ (p.edge _ _ b).2.1)).elim
    · exact (ny (fy ▸ (p.edge _ _ a).2.1)).elim
    · exact p.injective d e g a b
  · rintro d g h (⟨rfl,rfl⟩ | a) (⟨rfl,rfl⟩ | b)
    · exact ne rfl
    · exact ny (p.edge _ _ b).1
    · exact nx (p.edge _ _ a).2.1
    · exact p.separate d g h a b
  · rintro d (rfl | rfl | hd) h
    · exact .inl ⟨_,.inl ⟨rfl,rfl⟩⟩
    · exact .inr ⟨_,.inl ⟨rfl,rfl⟩⟩
    · rcases p.cover d hd h with ⟨g,hg⟩ | ⟨e,he⟩
      · exact .inl ⟨g,.inr hg⟩
      · exact .inr ⟨e,.inr he⟩

private theorem pairList (xs : List Y) (nd : xs.Nodup) (walk : Steps Q xs)
    (last : ∀ t, xs.getLast? = some t → ¬ D t) :
    ∃ M, Pairing (fun z => z ∈ xs) D Q M := by
  match xs with
  | [] =>
    exact ⟨fun _ _ => False,⟨by simp,by simp,by simp,by simp,by simp⟩⟩
  | x :: xs =>
    have n := List.nodup_cons.mp nd
    by_cases hx : D x
    · match xs with
      | [] => exact (last x rfl hx).elim
      | y :: ys =>
        have nt := List.nodup_cons.mp n.2
        have w : Steps Q ys := by
          cases ys with
          | nil => trivial
          | cons => exact walk.2.2
        have f : ∀ t, ys.getLast? = some t → ¬ D t := by
          intro t ht
          cases ys with
          | nil => contradiction
          | cons => exact last t (by simpa using ht)
        obtain ⟨M,p⟩ := pairList ys nt.2 w f
        obtain ⟨ne,nx⟩ := not_or.mp (fun e => n.1 (List.mem_cons.mpr e))
        exact ⟨_,(p.add hx walk.1 ne nx nt.1).congr (by simp)⟩
    · have w : Steps Q xs := by
        cases xs with
        | nil => trivial
        | cons => exact walk.2
      have f : ∀ t, xs.getLast? = some t → ¬ D t := by
        intro t ht
        cases xs with
        | nil => contradiction
        | cons => exact last t (by simpa using ht)
      obtain ⟨M,p⟩ := pairList xs n.2 w f
      exact ⟨_,(p.skip hx).congr (by simp)⟩

theorem pair {u v : Y} (h : Hamilton S Q u v) (sym : ∀ {x y}, Q x y → Q y x)
    (first : ¬ D u) : ∃ M, Pairing S D Q M := by
  obtain ⟨xs,nd,mem,walk,_,last⟩ := h.rev sym
  obtain ⟨_,p⟩ := pairList (D := D) xs nd walk
    (fun t ht => (Option.some.inj (last.symm.trans ht)) ▸ first)
  exact ⟨_,p.congr mem⟩

end Defects
end Pivot
