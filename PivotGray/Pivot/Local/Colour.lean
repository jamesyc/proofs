module
public import Pivot.Local.ColourOrder
public import Pivot.Chain.InwardPair

/-! # The open cycle at the right state -/
@[expose] public section
namespace Pivot.Line
variable {n : Nat}

theorem inward_rule (n : Nat) : InwardRule n := by
  intro G l r p q
  exact inward_pair G

theorem openRight (G : Line n) {l r : State n} (hn : 0 < n)
    (h : ∀ j, j ≤ n → H j) (hl : Left G l) (hr : Right G r)
    (ne : ∀ i, l i ≠ r i) (nj : ¬ HasJump G)
    (simple : ∀ i : Fin n, i.val+1 < n → ∀ a ∈ G.labels i, G.head i a = rightHead i → a = r i)
    (extra : ∃ i a, Exit G i a ∧ a ≠ l i ∧ a ≠ r i)
    (first : ∀ a, Exit G ⟨0,hn⟩ a → a = l ⟨0,hn⟩) :
    ∃ w, Flip r w ∧ Hamilton (fun z => G.Valid z ∧ z ≠ r) Flip (firstBreak l r) w :=
  Departure.opened hn h (fun j _ => inward_rule j) hl hr ne nj simple extra first

end Pivot.Line

