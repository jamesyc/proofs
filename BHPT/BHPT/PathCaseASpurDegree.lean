module
public import BHPT.AtomDecompAMaverage
public import BHPT.TerminalOrdinaryHandshake

@[expose] public section

/-! The edge-specific uniform terminal draws use the existing
SpurChain. The marginal of every unmarked site is literally preserved
even with multiple marked children at one ordinary parent. -/
namespace BHPT.AtomPrep.SpurChain
open Coins Nibble Binary BulkPattern PinMerge
variable {v g : Nat} {p : Rat} {S : AtomTemplate v g} {E : EdgeLaw v}
    {R : RootedBulk S} (U : SpurChain R) (B : TrialBounds E p)

/-- Source-averaged, N-scaled one-site price on the actual spurred job. -/
theorem scaled_marginal (x : Fin S.free) (y : Fin v) :
    (v:Rat)*((List.finRange v).map fun u =>
        E.onHost u*price (U.atAnchor B u) (single S.free x.val y)).sum =
      if U.marked x.val then 1 else (E.orient (R.polarity B x.val)).first y := by
  rw [U.average_single B]
  have one := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr B.order_pos))
  split
  · exact one
  · unfold EdgeLaw.onHost
    simp only [Rat.div_def]
    calc
      _ = (E.orient (R.polarity B x.val)).first y*((v:Rat)*(v:Rat)⁻¹) := by
        rw [←Rat.mul_assoc,Rat.mul_comm (v:Rat) _,Rat.mul_assoc]
      _ = _ := by rw [one,Rat.mul_one]

noncomputable def degreeMass (y : Fin v) :=
  ((List.finRange S.free).map fun x =>
    (localDegree S x:Rat)*((v:Rat)*((List.finRange v).map fun u =>
      E.onHost u*price (U.atAnchor B u) (single S.free x.val y)).sum)).sum

/-- Add every marked leaf correction. Degree is a linear first
moment: there is no pair-interaction assumption, including siblings
with the same parent. The claim allows general weights at each mark
and specializes to a simple signed count if each mark is a true leaf. -/
theorem degree_exact (y : Fin v) :
    U.degreeMass B y =
      ((List.finRange S.free).map fun x => (localDegree S x:Rat)*R.firstMass B y x).sum +
      ((List.finRange S.free).map fun x => if U.marked x.val then
          (localDegree S x:Rat)*(1-R.firstMass B y x) else 0).sum := by
  rw [degreeMass,←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [U.scaled_marginal B]
  change (localDegree S x:Rat)*(if U.marked x.val then 1 else R.firstMass B y x)=_
  by_cases m : U.marked x.val=true <;> simp [m] <;> grind

theorem degree_leaf_correction (y : Fin v)
    (leaf : ∀ x : Fin S.free,U.marked x.val=true→localDegree S x=1) :
    U.degreeMass B y =
      ((List.finRange S.free).map fun x => (localDegree S x:Rat)*R.firstMass B y x).sum +
      ((List.finRange S.free).map fun x => if U.marked x.val then 1-R.firstMass B y x else 0).sum := by
  rw [U.degree_exact B]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  by_cases q : U.marked x.val=true
  · simp [q,leaf x q]
  · simp [q]

end BHPT.AtomPrep.SpurChain
