module
public import BHPT.PathChestVacancy

@[expose] public section

/-! The crossing correction is available on any layer meeting
the stated post-deletion tolerance. In particular there is no
separate routing premise on the first actual working graph. -/
namespace BHPT.PathCase.Engine
open Linear Vacancy

variable {b a m t k : Nat} {E R A : ArcStock b} {M I O V : List (Fin b)}
  {p ρ d e : Rat}

def reciprocalBound (k : Nat) := 2*((k^8:Nat):Rat)

theorem current (q : Layer E a m p e M I O) (ha : 4 ≤ a) (mp : 0 < m)
    (ok : Valid R) (left : Regular R M I p d) (right : Regular R M O p d)
    (hp : 0 ≤ p ∧ p ≤ 1) (thick : 1 ≤ k*p)
    (rate : 0 ≤ ρ ∧ ρ ≤ 1) (tol : 0 ≤ d) (fit : reciprocalBound k*d ≤ 1) :
    Adequate ⟨R,I,O,p,ρ⟩ M (reciprocalBound k) d := by
  have pos := Nat.lt_of_lt_of_le mp q.ample
  have rel : I.length ≤ O.length := by have h := q.step.halves' ha;have l := q.step.split;omega
  exact ⟨ok,q.step.sub,q.step.outer,mass_pos pos,mass_pos (Nat.lt_of_lt_of_le pos rel),
    Rat.natCast_le_natCast.mpr rel,left,right,left.rich hp thick fit,right.rich hp thick fit,
    tol,Rat.mul_nonneg (by decide) Rat.natCast_nonneg,rate⟩

theorem first_adjustment (q : Vortex E a m t p M I O V A R) (ha : 4 ≤ a)
    (mp : 0 < m) (tp : 0 < t)
    (hp : 0 ≤ p ∧ p ≤ 1) (thick : 1 ≤ k*p) (rate : 0 ≤ ρ ∧ ρ ≤ 1)
    (fit : 6*k^8 ≤ t) :
    ∃ IO OI, Corrected ⟨R,I,O,p,ρ⟩
      (36*(3*(t:Rat)⁻¹)*(reciprocalBound k*reciprocalBound k)) IO OI := by
  have h0 := Rat.natCast_pos.mpr tp
  have h1 := Rat.le_of_lt (Rat.inv_pos.mpr h0)
  have high : reciprocalBound k*(3*(t:Rat)⁻¹) ≤ 1 := by
    have h := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr fit) h1
    rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt h0),Rat.natCast_mul,Rat.natCast_ofNat] at h
    unfold reciprocalBound;grind
  exact correct (current q.first ha mp q.openGraph.rest.1 q.currentInner q.currentOuter
    hp thick rate (Rat.mul_nonneg (by decide) h1) high)

end BHPT.PathCase.Engine
