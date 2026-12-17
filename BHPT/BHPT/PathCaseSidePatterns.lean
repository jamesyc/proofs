module
public import BHPT.PathCaseRunCompose

@[expose] public section

/-! Exact signed side bookkeeping for E and F. All five side words
are literal finite data; the proofs of the per-word local charges
are kernel reductions, not a scan over host orders. -/

namespace BHPT.PathCase

inductive FPattern
  | correctionAcross | correctionMinus | correctionPlus
  | ordinaryAcross | ordinaryMinus
  deriving DecidableEq

namespace FPattern

def word : FPattern → Vector Bool 12
  | .correctionAcross => #v[false,false,true,true,false,true,true,false,false,false,true,true]
  | .correctionMinus => #v[false,true,true,false,true,true,false,false,false,true,true,false]
  | .correctionPlus => #v[true,false,false,false,true,true,false,true,true,false,false,true]
  | .ordinaryAcross => #v[false,false,true,true,false,false,true,true,false,false,true,true]
  | .ordinaryMinus => #v[false,true,true,false,false,true,true,false,false,true,true,false]

def positive : FPattern → Option (Fin 12)
  | .correctionAcross => some 8
  | .correctionMinus => some 7
  | .correctionPlus => some 2
  | _ => none

def negative : FPattern → Option (Fin 12)
  | .correctionAcross => some 4
  | .correctionMinus => some 3
  | .correctionPlus => some 6
  | _ => none

def fixed (p : FPattern) (x : Fin 12) : Bool :=
  x == 0 || x == 11 || p.positive == some x || p.negative == some x

def side (p : FPattern) (i : Fin 12) : Bool := p.word.get i

def isMinus (p : FPattern) (e : Fin 11) : Bool :=
  !p.side e.castSucc && !p.side e.succ

def isPlus (p : FPattern) (e : Fin 11) : Bool :=
  p.side e.castSucc && p.side e.succ

def isCross (p : FPattern) (e : Fin 11) : Bool :=
  p.side e.castSucc != p.side e.succ

def counts (p : FPattern) : Nat × Nat × Nat :=
  let all := List.finRange 11
  (all.countP p.isMinus, all.countP p.isPlus, all.countP p.isCross)

def charge (p : FPattern) (i : Fin 12) : Int :=
  ((List.finRange 11).map fun e =>
    if i = e.castSucc ∨ i = e.succ then
      if p.isCross e then -1 else 1
    else 0).sum

def requestSign (p : FPattern) : Int :=
  if p.side 0 = p.side 11 then 1 else -1

def requestCharge (p : FPattern) (i : Fin 12) : Int :=
  if i = 0 ∨ i = 11 then p.requestSign else 0

def correction (p : FPattern) (i : Fin 12) : Int :=
  if p.positive = some i then 2 else if p.negative = some i then -2 else 0

theorem counts_exact (p : FPattern) : p.counts =
    match p with
    | .correctionAcross | .ordinaryAcross => (3,3,5)
    | .correctionMinus | .ordinaryMinus => (2,3,6)
    | .correctionPlus => (3,2,6) := by
  cases p <;> decide

theorem no_adjacent_fixed (p : FPattern) :
    ∀ e : Fin 11, (p.fixed e.castSucc && p.fixed e.succ) = false := by
  cases p <;> decide

theorem exact_charge (p : FPattern) :
    ∀ i : Fin 12, p.charge i + p.requestCharge i = p.correction i := by
  cases p <;> decide

theorem positive_negative_same_side (p : FPattern) :
    ∀ x y : Fin 12, p.positive = some x → p.negative = some y → p.side x = p.side y := by
  cases p <;> decide

/-- If the old discrepancy is positive at the first corrected site
and negative at the second, the two even discrepancies move toward
zero by two each. No parity-only assertion substitutes for the
exact decrease. -/
theorem correction_decreases (d₁ d₂ : Int) (h₁ : 2 ≤ d₁) (h₂ : d₂ ≤ -2) :
    (d₁-2).natAbs + (d₂+2).natAbs + 4 = d₁.natAbs + d₂.natAbs := by
  omega

end FPattern

namespace EFlip

def diagonal (s x y : Bool) : Int := if x = s ∧ y = s then 1 else 0

/-- Change from flipping the central site at position 3, with its
neighbors at positions 2 and 4 fixed. -/
def delta (s l m r : Bool) : Int :=
  diagonal s l (!m) + diagonal s (!m) r - diagonal s l m - diagonal s m r

theorem same_outer (l m : Bool) :
    delta l l m l = if l = m then -2 else 2 := by
  cases l <;> cases m <;> decide

theorem opposite_stock_unchanged (l m : Bool) : delta (!l) l m l = 0 := by
  cases l <;> cases m <;> decide

theorem opposite_outer (l m : Bool) :
    delta l l m (!l) = if l = m then -1 else 1 := by
  cases l <;> cases m <;> decide

theorem opposite_outer_other (l m : Bool) :
    delta (!l) l m (!l) = if l = m then 1 else -1 := by
  cases l <;> cases m <;> decide

end EFlip

/-- Actual residual counts after E; the size tracks the actual
retained J1 requests, not an approximation to their number. -/
theorem after_E_total (j₀ jmm jpp jmp : Nat) :
    (j₀+2*jmm+3*jpp+3*jmp) +
    (j₀+3*jmm+2*jpp+3*jmp) +
    (j₀+6*jmm+6*jpp+5*jmp) =
      3*j₀ + 11*(jmm+jpp+jmp) := by omega

theorem after_D_total (j₀ j₁ j₂ : Nat) :
    (3*j₀+11*j₁+7*j₂) + 8*j₀ = 11*j₀+11*j₁+7*j₂ := by omega

end BHPT.PathCase
