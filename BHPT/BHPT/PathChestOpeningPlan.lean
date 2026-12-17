module
public import BHPT.PathChestOpeningScales

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep

variable {c d k b : Nat}

namespace Orders

variable (U : Orders c d k)


def h := menuInv U.u U.v U.w
def l := commonInv U.u
def K := testScale U.u U.v U.w

def threshold := max (max (floorLaunch U.u U.v U.w) U.z)
    (max (2*U.f) (10000*U.u))

def slack (b : Nat) := hostOrder b / U.u
def rows (b : Nat) := hostOrder b / U.v
def middle (b : Nat) := hostOrder b / U.w
def long (b : Nat) := hostOrder b / U.f
def short (b : Nat) := U.rows b - U.middle b - U.long b
def errors (b : Nat) := hostOrder b / U.z

def pending (b : Nat) := U.rows b - 1
def pathEdges (b : Nat) :=
  11*(U.middle b * U.rows b) + 11*(U.long b * U.long b) + 7*(U.short b*U.rows b)
def parityEdges (b : Nat) := hostOrder b + U.slack b

theorem constants :
    100000000*c ≤ U.u ∧ 10000 ≤ U.u ∧ 10000*d ≤ U.u ∧ 10000*k ≤ U.u := by
  have p := U.small
  unfold budgetBase at p
  omega

theorem monotone : 400*U.u ≤ U.v ∧ 20000*U.v ≤ U.w ∧ 20*U.w ≤ U.f := by
  have q := U.separated
  unfold reserveInv at q
  refine ⟨?_,U.sparse,by omega⟩
  apply Nat.le_trans _ U.rare
  have p : U.u ≤ U.u*U.u :=
    Nat.le_mul_of_pos_left U.u (by have := U.constants; omega)
  rw [show (2*U.u)*(2*U.u)=4*(U.u*U.u) by rw [show (4:Nat)=2*2 by decide];ac_rfl]
  omega

theorem positive : 0 < U.u ∧ 0 < U.v ∧ 0 < U.w ∧ 0 < U.f := by
  have := U.constants
  have := U.monotone
  omega

end Orders

end BHPT.PathCase.StageG
