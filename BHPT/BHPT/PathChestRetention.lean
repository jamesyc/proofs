module
public import BHPT.PathChestLocalEdits

@[expose] public section

namespace BHPT.PathCase.Engine.Cascade
open Linear Round Vacancy Clear
variable {b : Nat} {E X Y R A : ArcStock b} {M I O Z V L : List (Fin b)}
  {p d e q : Rat} {D : List (Trio b)} {v : Data b}

/-! Maintain all zero-loss statements on the next inner graph as
edge membership facts, not merely bounds on degrees. -/

theorem Held.precise (h : Held E X M) (sub : X ⊆ E)
    (reg : Regular E M M p d) (nd : M.Nodup) (tol : d ≤ q) : Regular X M M p q := by
  have pay : Account E X [] M := fun f hf => .inr (h _ hf)
  apply transfer (e:=0) pay sub _ Rat.le_refl (List.Subset.refl _) nd reg
  · rw [Rat.mul_zero,Rat.zero_add]
    exact Rat.mul_le_mul_of_nonneg_right tol (mass0 _)
  · intro u _
    simp [incident,fan,mass]

theorem Held.move (h : Held E v.E v.I) (a : Descent v Z D e Y) (s : Z ⊆ v.I) :
    Held E Y Z := by
  intro f hf
  have p := rim_iff.mp hf
  have now := h _ (rim_iff.mpr ⟨p.1,s p.2.1,s p.2.2⟩)
  exact a.preserved s (rim_iff.mpr ⟨now,p.2⟩)

theorem Held.debit (h : Held E v.E v.I) (a : Descent v Z D e Y) (vx : v.E ⊆ E) :
    Y ⊆ E ∧ ∃ R, Account E Y R v.I ∧ ∀ u ∈ sites v.I, mass (incident R u) ≤ e := by
  obtain ⟨R,f,b,_⟩ := a.descent
  exact ⟨fun _ t => vx (rim_iff.mp (a.sub t)).1,
    R,fun _ t => List.mem_append.mp (f.symm.subset
      (rim_iff.mpr ⟨h _ t,(rim_iff.mp t).2⟩)),b⟩

/-- The sizes used by the geometric induction. The bottom layer
has no protected successor labels. -/
structure SmallPart (a : Nat) (I Z : List (Fin b)) : Prop where
  nd : Z.Nodup
  sub : Z ⊆ I
  small : a*Z.length ≤ 2*I.length

variable {a m : Nat}

theorem empty (a : Nat) (I : List (Fin b)) : SmallPart a I [] :=
  ⟨List.nodup_nil,List.nil_subset _,by simp⟩

theorem part (l : Layer E a m p d M I O) : SmallPart a M I :=
  ⟨(List.nodup_append.mp (l.step.part.symm.nodup l.simple)).1,l.step.sub,l.step.upper⟩

theorem order_O (l : Layer E a m p d M I O) : O ⊆ M :=
  fun _ h => l.step.part.subset (List.mem_append_right _ h)

theorem order_length (l : Layer E a m p d M I O) (hi : 6 ≤ a) :
    M.length ≤ 2*a*O.length := by
  have h := Nat.le_trans (Nat.mul_le_mul_right I.length hi) l.step.upper
  have b := l.step.split
  exact Nat.le_trans (by omega : M.length ≤ 2*1*O.length)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))

/-- Regularity on an equivalent central list (word labels do not
depend on the order of this list). -/
theorem permute (f : M.Perm I) (h : Regular E M O p d) :
    Regular E I O p d :=
  h.restrict f.symm.subset

end BHPT.PathCase.Engine.Cascade
