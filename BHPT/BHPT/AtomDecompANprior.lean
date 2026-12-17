module
public import BHPT.AtomDecompAMaverage

@[expose] public section

/-! The exact ordered tuple prior for the new law is built from
the same concrete chronology as the kernels audited above. Charge
ceilings apply also to tuples that later fail injectivity. -/
namespace BHPT.AtomPrep
open Coins Binary Nibble BulkPattern
variable {v g : Nat} {p α : Rat} {S : AtomTemplate v g} {E : EdgeLaw v}
    {R : RootedBulk S}

namespace Spur

theorem fewer (m : Flags) (X : BulkPattern v) :
    (pins (erase m X)).length≤(pins X).length := by
  induction X generalizing m with
  | nil => exact Nat.le_refl _
  | cons b X ih =>
    have h := ih (later m)
    cases b <;> cases z : m 0 <;>
      simp only [erase,z,Bool.false_eq_true,ite_false,ite_true,pins,List.filterMap_cons,
        id_eq,List.length_cons] at h ⊢ <;> omega

theorem one_rate (B : TrialBounds E p) (rate : (v:Rat)*p≤α) : 1≤α := by
  have a := rat_sum_map_le (List.finRange v) (E.orient true).onHost (fun _ => p)
    (fun y _ => B.point true y)
  rw [marginal_normalized _ B.order_pos,rat_sum_const,List.length_finRange] at a
  exact Rat.le_trans a rate

theorem pow_mono (one : 1≤α) {n j : Nat} (less : n≤j) : α^n≤α^j := by
  have z : 0≤α := by grind
  induction less with
  | refl => exact Rat.le_refl
  | @step j _ ih =>
    rw [Rat.pow_succ]
    have t := Rat.mul_le_mul_of_nonneg_left one (Rat.pow_nonneg (n:=j) z)
    rw [Rat.mul_one] at t
    exact Rat.le_trans ih t

end Spur
namespace SpurChain
variable (U : SpurChain R) (B : TrialBounds E p)

def ideal (free : 0<S.free) : BulkPrior v S.free where
  mass := BulkPrior.point (U.actualSteps B)
  cap := p^(U.actualSteps B).length
  cap0 := Rat.pow_nonneg B.nonneg
  interval := BulkPrior.point_interval B.nonneg _
  total := by
    have a := (BulkPrior.ofSteps (U.actualSteps B) B.nonneg).total
    change ((labelTuples v (U.actualSteps B).length).map (BulkPrior.point (U.actualSteps B))).sum=1 at a
    rwa [U.actual_length B free] at a

def unitPrice (X : BulkPattern v) (u : Fin v) : Rat :=
  (v:Rat)^(pins X).length*price (U.atAnchor B u) X

def unitAverage (X : BulkPattern v) :=
  ((List.finRange v).map fun u => E.onHost u * U.unitPrice B X u).sum

theorem cost_eq (X : BulkPattern v) (size : X.length=S.free) (pos : 0<S.free) :
    U.unitPrice B X=PinMerge.unitPrice R B (Spur.erase U.marked X) :=
  funext (U.erased B X size pos)

theorem average_eq (X : BulkPattern v) (size : X.length=S.free) (pos : 0<S.free) :
    U.unitAverage B X=PinMerge.unitAverage R B (Spur.erase U.marked X) := by
  rw [unitAverage,U.cost_eq B X size pos]
  rfl

end SpurChain
end BHPT.AtomPrep
