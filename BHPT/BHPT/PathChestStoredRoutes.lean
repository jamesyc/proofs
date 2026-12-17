module
public import BHPT.PathChestReceiptSafety

@[expose] public section

namespace BHPT.PathCase.StageG
variable {b j r g n t W N k : Nat} {L : SideLayout b}
  {G H : Graph (hostOrder b)} {S : List (Fin j × Fin b)}
  {M : Fin j → List (Fin (hostOrder b))} {J : FProgram (hostOrder b) g n}

/-! Disjoint paid prefixes, before Stage F. Both outer arms use real
host sites, and all ten of their vertices are forbidden to the
future two new sites. Neither the F nor the G outcome is an input. -/

structure BridgeE (L : SideLayout b) (S : List (Fin j × Fin b))
    (M : Fin j → List (Fin (hostOrder b))) (H : Graph (hostOrder b)) where
  key : Fin j × Fin b
  listed : key ∈ S
  arm : OuterEleven H
  start : arm.left.site (Fin.last 4) = L.left.toFun key.2
  finish : arm.right.site 0 = L.right.toFun key.2
  leftStored : ∀ i, arm.left.site i ∈ M key.1
  rightStored : ∀ i, arm.right.site i ∈ M key.1

inductive Staged (J : FProgram (hostOrder b) g n) (L : SideLayout b)
    (S : List (Fin j × Fin b)) (M : Fin j → List (Fin (hostOrder b)))
    (H : Graph (hostOrder b)) : Nat → Type where
  | retained {k : Nat} (R : Run H k) : Staged J L S M H k
  | bridge (R : BridgeE L S M H) : Staged J L S M H 11
  | long (i : Fin n) : Staged J L S M H 11

namespace Staged

def key : Staged J L S M H k → Option (KeyE b j n)
  | .retained _ => none
  | .bridge R => some (.inl R.key)
  | .long i => some (.inr i)

def first : Staged J L S M H k → Fin (hostOrder b)
  | .retained R => R.site 0
  | .bridge R => R.arm.left.site 0
  | .long i => (J.ends i).1

def last : Staged J L S M H k → Fin (hostOrder b)
  | .retained R => R.site (Fin.last _)
  | .bridge R => R.arm.right.site (Fin.last 4)
  | .long i => (J.ends i).2

def stored : Staged J L S M H k → Fin (hostOrder b) → Prop
  | .retained R, x => R.interior x
  | .bridge R, x =>
    (∃ i : Fin 5, 0<i.val ∧ R.arm.left.site i=x) ∨
    (∃ i : Fin 5, i.val<4 ∧ R.arm.right.site i=x)
  | .long _, _ => False

def storedEdges : Staged J L S M H k → List (Edge (hostOrder b))
  | .retained R => R.edges
  | .bridge R => R.arm.left.edges ++ R.arm.right.edges
  | .long _ => []

end Staged

def aligned {α : Type} (a b c d : α) := (a=c ∧ b=d) ∨ (a=d ∧ b=c)

theorem aligned.trans {α : Type} {a b c d x y : α}
    (h : aligned a b c d) (k : aligned c d x y) : aligned a b x y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact k
  · rcases k with p|p
    · exact .inr p.symm
    · exact .inl p.symm

end BHPT.PathCase.StageG
