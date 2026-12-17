module
public import BHPT.TerminalOrdinaryFlux

@[expose] public section

/-! The P1 parent orientation can be read with an untitled seat
plan. Changing edge law, rates or trial bounds does not alter the
binary rooted orientation. Thus defining the tilt from its parent
roster is not a fixed point depending on an already tilted board. -/
namespace BHPT.AtomPrep
open Coins Nibble Binary BulkPattern
variable {v g : Nat} {p₁ p₂ : Rat} {E₁ E₂ : EdgeLaw v}

theorem BulkChain.create_side_irrel (B₁ : TrialBounds E₁ p₁) (B₂ : TrialBounds E₂ p₂)
    (b : Bool) (n : Nat) (π : Nat→Nat) (up : GoesUp π n) :
    (create B₁ b n π up).tree.side=(create B₂ b n π up).tree.side := by
  induction n generalizing π with
  | zero => rfl
  | succ n ih =>
    let ρ := fun i => π (i+1)-1
    have u : GoesUp ρ n := by
      intro i h
      have e := up (i+1) (by omega)
      unfold ρ
      omega
    let A := create B₁ b n ρ u
    let B := create B₂ b n ρ u
    have h : A.tree.side=B.tree.side := ih ρ u
    have ht : π 0-1<A.tree.side.length := by
      rw [A.side_size]
      have e := up 0 (Nat.zero_lt_succ n)
      omega
    have hb : π 0-1<B.tree.side.length := h ▸ ht
    change (!A.tree.side[π 0-1])::A.tree.side=(!B.tree.side[π 0-1])::B.tree.side
    have q := congrArg (fun l : List Bool=>l[π 0-1]?) h
    rw [List.getElem?_eq_getElem ht,List.getElem?_eq_getElem hb] at q
    rw [List.cons.injEq]
    exact ⟨congrArg Bool.not (Option.some.inj q),h⟩

namespace RootedBulk
variable {S : AtomTemplate v g} (R : RootedBulk S)

theorem polarity_irrel (B₁ : TrialBounds E₁ p₁) (B₂ : TrialBounds E₂ p₂) (i : Nat) :
    R.polarity B₁ i=R.polarity B₂ i := by
  unfold polarity BulkChain.sense
  split
  next =>
    exact congrArg (fun l : List Bool=>l[i]?.getD false)
      (BulkChain.create_side_irrel B₁ B₂ true _ _ _)
  next =>
    exact congrArg (fun l : List Bool=>l[i]?.getD false)
      (BulkChain.create_side_irrel B₁ B₂ true _ _ _)

end RootedBulk
end BHPT.AtomPrep
