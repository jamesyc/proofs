module
public import BHPT.DyadicTailScale

@[expose] public section

/-! One explicit dyadic order threshold for normalized concentration.
The two constraints correspond to the jump and variance budgets.
They do not impose a probability model or require independent tests. -/
namespace BHPT.Nibble.DyadicSize

def logCut (r : Rat) := 2^(16+r.ceil.toNat)

theorem logCut_spec (A : Rat) : ∀ N : Nat, N≥logCut A → 16≤N.log2 ∧ A≤(N.log2:Rat) := by
  let J := 16+A.ceil.toNat
  have h : A≤(J:Rat) := by
    have ac := Rat.le_ceil (x := A)
    have ci : A.ceil≤(J:Int) := by dsimp [J]; omega
    exact Rat.le_trans ac (by rw [←Rat.intCast_natCast,Rat.intCast_le_intCast]; exact ci)
  intro N H
  change 2^J ≤ N at H
  have nz : N≠0 := by have q := Nat.pow_pos (n := J) (by decide : 0<2); omega
  have jn := (Nat.le_log2 nz).mpr H
  exact ⟨by dsimp [J] at jn; omega,Rat.le_trans h (Rat.natCast_le_natCast.mpr jn)⟩

def cost (K : Nat) (z A : Rat) : Rat :=
  let t := ((K+3:Nat):Rat)/z
  max (4*A*t) (16*A*t*t)

def cutoff (K : Nat) (z A : Rat) : Nat := logCut (cost K z A)

theorem ready (K : Nat) (z A : Rat) (N : Nat) (h : cutoff K z A ≤ N) :
    16 ≤ N.log2 ∧ 4*A*(((K+3:Nat):Rat)/z) ≤ (N.log2:Rat) ∧
      16*A*(((K+3:Nat):Rat)/z)*(((K+3:Nat):Rat)/z) ≤ (N.log2:Rat) := by
  obtain ⟨x,y⟩ := logCut_spec (cost K z A) N h
  dsimp only [cost] at y
  rw [Rat.max_def] at y
  refine ⟨x,?_,?_⟩ <;> split at y <;> grind

end BHPT.Nibble.DyadicSize
