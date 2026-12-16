module
public import Pivot.Chain.JumpMark

/-! # Parallel reduction for clockwise listings -/
@[expose] public section
namespace Pivot
open Line

def Line.InternalExitAt {n} (G : Line n) (i : Fin n) (a : Nat) :=
  0 < i.val ∧ i.val + 1 < n ∧ Exit G i a

namespace Ring
variable {k : Nat} (P : Ring k)

/-- No two labels at the same position have the same head. -/
def Distinct := ∀ i a b, a ∈ P.G.labels i → b ∈ P.G.labels i →
  P.G.head i a = P.G.head i b → a = b

def Redundant (i : Fin (k+1)) (b : Nat) := b ∈ P.G.labels i ∧ b ≠ P.l i ∧ b ≠ P.c i ∧
  ∃ a ∈ P.G.labels i, a ≠ b ∧ P.G.head i a = P.G.head i b

theorem of_irredundant (h : ¬ ∃ i b, P.Redundant i b) : P.Distinct := by
  intro i a b ma mb eq
  by_cases ne : a = b
  · exact ne
  have keepB : b = P.l i ∨ b = P.c i := by
    by_cases e : b = P.l i
    · exact .inl e
    · exact .inr (Classical.byContradiction
        (fun f => h ⟨i,b,mb,e,f,a,ma,ne,eq⟩))
  have keepA : a = P.l i ∨ a = P.c i := by
    by_cases e : a = P.l i
    · exact .inl e
    · exact .inr (Classical.byContradiction
        (fun f => h ⟨i,a,ma,e,f,b,mb,Ne.symm ne,eq.symm⟩))
  rcases keepA with rfl | rfl <;> rcases keepB with rfl | rfl
  · rfl
  · exact (P.head_ne i eq).elim
  · exact (P.head_ne i eq.symm).elim
  · rfl

theorem exits_erase {i b hl hc} {j : Fin (k+1)} {e}
    (ex : Exit P.G j e)
    (copy : ∃ a ∈ P.G.labels i, a ≠ b ∧ P.G.head i a = P.G.head i b) :
    ∃ d, Exit (P.erase i b hl hc).G j d := by
  by_cases eq : j = i ∧ e = b
  · obtain ⟨rfl,rfl⟩ := eq
    obtain ⟨a,ma,ne,he⟩ := copy
    exact ⟨a,(P.erase_mem _ _).mpr ⟨ma,fun _ => ne⟩,he.trans ex.2⟩
  · exact ⟨e,(P.erase_mem _ _).mpr ⟨ex.1,fun e f => eq ⟨e,f⟩⟩,ex.2⟩

/-- Suppress duplicate labels, retaining at least one true last exit and
the internal exit or jump which made the original problem feasible. -/
theorem reduceClock
    (simple : ∀ Q : Ring k, Q.Distinct → ∀ e, Q.LastExit e →
      (InternalExit Q.G ∨ HasJump Q.G) → Hamilton Q.G.Valid Flip Q.l Q.E)
    {e} (he : P.LastExit e) (active : InternalExit P.G ∨ HasJump P.G) :
    Hamilton P.G.Valid Flip P.l P.E := by
  let pairs := (List.finRange (k+1)).flatMap fun i => (P.G.labels i).map fun b => (i,b)
  suffices ∀ (n : Nat) (L : List (Fin (k+1) × Nat)), L.length ≤ n →
      (∀ i b, b ∈ P.G.labels i → (i,b) ∈ L) → Hamilton P.G.Valid Flip P.l P.E from
    this _ pairs (Nat.le_refl _) (fun i b hb =>
      List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨b,hb,rfl⟩⟩)
  intro n
  clear pairs
  induction n generalizing P e with
  | zero =>
    intro L len cover
    have := List.length_pos_of_mem (cover _ _ he.1)
    omega
  | succ n ih =>
    intro L len cover
    by_cases dup : ∃ i b, P.Redundant i b
    · obtain ⟨i,b,mb,bl,bc,a,ma,ne,eq⟩ := dup
      let Q := P.erase i b bl bc
      have copy : ∃ a ∈ P.G.labels i, a ≠ b ∧ P.G.head i a = P.G.head i b := ⟨a,ma,ne,eq⟩
      obtain ⟨d,hd⟩ := P.exits_erase (hl := bl) (hc := bc) he copy
      have hk := P.size
      apply P.restore (hl := bl) (hc := bc) ma mb ne eq
        (P.outside_exit bl bc (by simp; omega) he)
      have good : InternalExit Q.G ∨ HasJump Q.G := by
        rcases active with ⟨j,jp,jl,e,ex⟩ | jump
        · exact .inl ⟨j,jp,jl,P.exits_erase ex copy⟩
        · exact .inr (P.hasJump_erase jump copy)
      have len' : (L.erase (i,b)).length ≤ n := by
        rw [List.length_erase_of_mem (cover i b mb)]
        omega
      exact ih Q hd good (L.erase (i,b)) len' (by
        intro j c mc
        obtain ⟨m,n⟩ := (P.erase_mem _ _).mp mc
        have neq : (j,c) ≠ (i,b) := by
          intro f
          cases f
          exact n rfl rfl
        exact (List.mem_erase_of_ne neq).mpr (cover _ _ m))
    · exact simple P (P.of_irredundant dup) e he active

theorem distinct_exits (s : P.Distinct) {e} (he : P.LastExit e)
    (no : ¬ InternalExit P.G) : P.TwoExits e := by
  intro i a ex
  by_cases z : i = 0
  · subst i
    exact .inl ⟨rfl,s _ _ _ ex.1 P.exit_a.1 (ex.2.trans P.exit_a.2.symm)⟩
  by_cases t : i = Fin.last k
  · subst i
    exact .inr ⟨rfl,s _ _ _ ex.1 he.1 (ex.2.trans he.2.symm)⟩
  have nz : i.val ≠ 0 := fun eq => z (Fin.ext eq)
  have nt : i.val ≠ k := fun eq => t (Fin.ext eq)
  exact (no ⟨i,by omega,by omega,a,ex⟩).elim

theorem simplifyClock (h : ∀ j, j ≤ k+1 → H j)
    (internal : ∀ Q : Ring k, Q.Distinct → ∀ e, Q.LastExit e →
      InternalExit Q.G → Hamilton Q.G.Valid Flip Q.l Q.E)
    {e} (he : P.LastExit e) (active : InternalExit P.G ∨ HasJump P.G) :
    Hamilton P.G.Valid Flip P.l P.E := by
  apply P.reduceClock _ he active
  intro Q simple a ha condition
  by_cases yes : InternalExit Q.G
  · exact internal Q simple a ha yes
  obtain ⟨_,_,_,_,m⟩ := Q.markedJumpCore h ha (Q.distinct_exits simple ha yes)
    (condition.resolve_left yes)
  exact m.path

end Ring
end Pivot
