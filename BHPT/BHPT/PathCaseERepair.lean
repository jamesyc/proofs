module
public import BHPT.PathCaseSidePatterns

@[expose] public section

/-! The exact two-diagonal Stage-E repair. The adjustable bit is
position three; it does not occur in either end's next-two side
prefix. One mixed outer triple fixes odd parity, then same-side
outer triples move a single deficit by two. -/

namespace BHPT.PathCase.EFlip

structure SevenWord where
  a0 : Bool
  a1 : Bool
  a2 : Bool
  a3 : Bool
  a4 : Bool
  a5 : Bool
  a6 : Bool
  a7 : Bool

namespace SevenWord

def diag (w : SevenWord) (s : Bool) : Int :=
  diagonal s w.a0 w.a1+diagonal s w.a1 w.a2+diagonal s w.a2 w.a3+
    diagonal s w.a3 w.a4+diagonal s w.a4 w.a5+diagonal s w.a5 w.a6+diagonal s w.a6 w.a7

def flip (w : SevenWord) : SevenWord := {w with a3 := !w.a3}

def leftEnd (w : SevenWord) : Bool × Bool × Bool := (w.a0,w.a1,w.a2)

def rightEnd (w : SevenWord) : Bool × Bool × Bool := (w.a7,w.a6,w.a5)

@[simp] theorem untouched_left (w : SevenWord) : w.flip.leftEnd = w.leftEnd := rfl
@[simp] theorem untouched_right (w : SevenWord) : w.flip.rightEnd = w.rightEnd := rfl

theorem actual_diagonal (w : SevenWord) (s : Bool) :
    w.flip.diag s-w.diag s = delta s w.a2 w.a3 w.a4 := by
  unfold diag flip delta
  dsimp only
  omega

end SevenWord

def potential (a b : Int) : Nat := a.natAbs+b.natAbs+(if a%2=1 then 2 else 0)

theorem step_mixed_same_parity (l m r : Bool) (dl dr : Int)
    (p : dl%2=dr%2) :
    (dl-delta false l m r)%2=(dr-delta true l m r)%2 := by
  cases l <;> cases m <;> cases r <;> simp [delta,diagonal] <;> omega

theorem delta_menu (l m r : Bool) :
    (delta false l m r,delta true l m r) =
      match (l,m,r) with
      | (false,false,false) => (-2,0)
      | (false,true,false) => (2,0)
      | (true,true,true) => (0,-2)
      | (true,false,true) => (0,2)
      | (false,false,true) | (true,false,false) => (-1,1)
      | (false,true,true) | (true,true,false) => (1,-1) := by
  cases l <;> cases m <;> cases r <;> decide

/-- The actual menu contains a strictly improving triple for every
nonzero two-deficit state of the correct parity. The odd penalty
accounts for the single parity fixer even if plain L1 does not fall. -/
theorem mode_exists (a b : Int) (h : a%2=b%2) (nz : a≠0 ∨ b≠0) :
    ∃ l m r : Bool,
      potential (a-delta false l m r) (b-delta true l m r)+2 ≤ potential a b := by
  by_cases even : a%2=0
  · have e : b%2=0 := h.symm.trans even
    rcases nz with a0 | b0
    · by_cases pos : 0<a
      · refine ⟨false,true,false,?_⟩
        have g := delta_menu false true false
        have ga := congrArg Prod.fst g
        have gb := congrArg Prod.snd g
        change delta false false true false = 2 at ga
        change delta true false true false = 0 at gb
        rw [ga,gb]
        unfold potential
        split <;> (try split) <;> omega
      · refine ⟨false,false,false,?_⟩
        have g := delta_menu false false false
        have ga := congrArg Prod.fst g
        have gb := congrArg Prod.snd g
        change delta false false false false = -2 at ga
        change delta true false false false = 0 at gb
        rw [ga,gb]
        unfold potential
        split <;> (try split) <;> omega
    · by_cases pos : 0<b
      · refine ⟨true,false,true,?_⟩
        have g := delta_menu true false true
        have ga := congrArg Prod.fst g
        have gb := congrArg Prod.snd g
        change delta false true false true = 0 at ga
        change delta true true false true = 2 at gb
        rw [ga,gb]
        unfold potential
        split <;> (try split) <;> omega
      · refine ⟨true,true,true,?_⟩
        have g := delta_menu true true true
        have ga := congrArg Prod.fst g
        have gb := congrArg Prod.snd g
        change delta false true true true = 0 at ga
        change delta true true true true = -2 at gb
        rw [ga,gb]
        unfold potential
        split <;> (try split) <;> omega
  · have o : a%2=1 := by omega
    have ob : b%2=1 := h.symm.trans o
    by_cases pos : 0<a
    · refine ⟨false,true,true,?_⟩
      have g := delta_menu false true true
      have ga := congrArg Prod.fst g
      have gb := congrArg Prod.snd g
      change delta false false true true = 1 at ga
      change delta true false true true = -1 at gb
      rw [ga,gb]
      unfold potential
      split <;> (try split) <;> omega
    · refine ⟨false,false,true,?_⟩
      have g := delta_menu false false true
      have ga := congrArg Prod.fst g
      have gb := congrArg Prod.snd g
      change delta false false false true = -1 at ga
      change delta true false false true = 1 at gb
      rw [ga,gb]
      unfold potential
      split <;> (try split) <;> omega

/-- The two exact repaired quotas imply the crossing quota by the
seven-edge and residual-edge budgets, with no new rounding. -/
theorem crossing_exact (a b c a' b' c' : Nat)
    (total : a+b+c=a'+b'+c') (left : a=a') (right : b=b') : c=c' := by omega

end BHPT.PathCase.EFlip
