module
public import BHPT.PathChestPaidExit

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine Engine.Linear Engine.Cascade
variable {b j r g n t H P Q W N : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {S : List (Fin j × Fin b)} {F : FStock L j} {M : Fin j → List (Fin (hostOrder b))}
  {J : FProgram (hostOrder b) g n} {p : Rat}

/-! Finite choice of the inverse scale from the caller's stock
rounding. Here D is the post-terminal slack in the full padded
guest; W = D + 2r is the number of free slots before placement of
the r two-internal-vertex middle paths. -/

def scaleFor (u v w : Nat) := max (u*u) (max v w)

def launch (u v w : Nat) :=
  let s := scaleFor u v w
  max (max 12 v) (max (cutoff s) (2*precisionE s))

variable {u v w d : Nat}

structure Native (b j r g d u v w : Nat) : Prop where
  slack : hostOrder b ≤ u*d
  available : 2*d ≤ hostOrder b
  duties : hostOrder b ≤ v*(r+1)
  sparse : 100*(u*u)*(r+1) ≤ hostOrder b
  guests : hostOrder b ≤ w*j
  subset : j ≤ b
  route : 6*precisionE (scaleFor u v w)*g ≤ hostOrder b

theorem runway (large : launch u v w ≤ b) :
    12 ≤ b ∧ v ≤ b ∧ cutoff (scaleFor u v w) ≤ b ∧
      2*precisionE (scaleFor u v w) ≤ b := by
  dsimp only [launch] at large
  omega

theorem Native.spare (s : Native b j r g d u v w) (large : launch u v w ≤ b) :
    permitted b g (scaleFor u v w) := by
  have p := runway large
  have v := s.route
  rw [hostOrder,Nat.mul_assoc] at v
  unfold permitted
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem Native.columns (s : Native b j r g d u v w) (large : launch u v w ≤ b) :
    0 < d ∧ 0 < u ∧ 2*d+4*r ≤ 2*hostOrder b ∧ r ≤ b ∧ 48*(u*u)*r ≤ b := by
  have z := s.slack
  have f := s.available
  have lim := s.sparse
  have n := (runway large).1
  unfold hostOrder at *
  have du : 0 < d ∧ 0 < u := by
    constructor
    · by_cases e : d = 0
      · rw [e,Nat.mul_zero] at z; omega
      · omega
    · by_cases e : u = 0
      · rw [e,Nat.zero_mul] at z; omega
      · omega
  have q : 1 ≤ u*u := Nat.mul_pos du.2 du.2
  have r0 : r ≤ (u*u)*r := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right r q
  rw [Nat.mul_assoc,Nat.mul_add,Nat.mul_one] at lim
  rw [Nat.mul_assoc 48]
  omega

end BHPT.PathCase.StageG
