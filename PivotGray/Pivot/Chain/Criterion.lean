module
public import Pivot.Chain.Clockwise

/-!
# Two clockwise endpoint properties

The predicates are statements about lines of one specified size.
They allow all copies of projected labels and do not assume simplicity.
-/
@[expose] public section
namespace Pivot.Line

def HasJump {n : Nat} (G : Line n) : Prop :=
  ∃ i j : Fin n, i.val + 1 < j.val ∧ ∃ a ∈ G.labels i, G.head i a = some j

def FullClock (n : Nat) : Prop :=
  ∀ (G : Line n) (l c : State n), 2 < n → Left G l → Forward G c → Closing G c →
    (∀ i, l i ≠ c i) → (∃ i : Fin n, i.val + 1 = n ∧ ∃ e, Exit G i e) →
    (InternalExit G ∨ HasJump G) → Hamilton G.Valid Flip l (firstBreak l c)

def OneClock (n : Nat) : Prop :=
  ∀ (G : Line n) (l c : State n) (_hn : 2 < n), Left G l → Forward G c → Closing G c →
    (∀ i, l i ≠ c i) → InternalExit G →
    (∀ i : Fin n, i.val + 1 = n → ∀ e, ¬ Exit G i e) →
    (¬ Binary G l c ⟨0, by omega⟩ ∨ ¬ HasJump G) → Hamilton G.Valid Flip l (firstBreak l c)

end Pivot.Line
