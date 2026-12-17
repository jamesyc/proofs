module
public import BHPT.PathCaseADegreeRoleSplit

@[expose] public section

/-! The old banked ordinary census and the actual marked census are
used separately, then rejoined as one signed physical degree. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition PinColor
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g → Nat}
variable (B : BulkBoard R v c) (M : B.Changes)

noncomputable def spurSlotPrice (i : Fin g) (y : Fin v) :=
  slotFactor B.paint B.status B.tape B.ink.ordinarySlot i y

noncomputable def pathTwoPartPlan (z : Fin v) :=
  ((List.finRange g).map fun i =>
    B.slotPrice i z*B.ideal i z (B.plainPathDegree M)+B.spurSlotPrice i z*B.markedNominal M i).sum

noncomputable def pathTwoPartFee (e : Rat) (z : Fin v) :=
  ((List.finRange g).map fun i =>
    let q := B.census i z (B.plainPathDegree M) (B.plain_path_coeffs M)
    B.debit q e+q.ticket*(B.lost i z:Rat) +
      (B.pathRoleError*B.markedNominal M i+(B.spurSlotPrice i z).abs*B.markedOmitted M i z)).sum

theorem fractional_degree_plan (live : B.Current M)
    (loose : ∀ a,(B.cell a).Loose (M a))
    (markLeaf : ∀ a x,B.tagged M a x=true→localDegree (B.job a) x=1)
    (err0 : 0≤B.pathRoleError) (early : B.Earlier)
    (cost : D.Costed w v limit) (within : ∀ i,(F i).order≤v)
    (e : Rat) (z : Fin v)
    (banked : ∀ i,(B.census i z (B.plainPathDegree M) (B.plain_path_coeffs M)).Banked e) :
    Box ((v:Rat)*B.pathDegreePrice M z-B.pathTwoPartPlan M z)
      (B.allDegreeWeight*(B.pathRoleError+B.pathRoleError)+B.pathTwoPartFee M e z) := by
  have part := B.fractional_role_split M live markLeaf err0 z
  have sums : Box ((v:Rat)*B.pathSelectedByGuest M z-B.pathTwoPartPlan M z)
      (B.pathTwoPartFee M e z) := by
    rw [pathSelectedByGuest,pathTwoPartPlan,pathTwoPartFee,←rat_sum_map_scale,←rat_sum_map_sub]
    apply sum_box
    intro i _
    have x := (B.slot_bill early cost (within i) z (B.plainPathDegree M)
      (B.plain_path_coeffs M) (banked i)).both
    have y := B.marked_live_nominal M live loose i z
    rw [←B.marked_live_observed M i z] at y
    have s := x.add y
    simp only [Rat.mul_add]
    change Box ((v:Rat)*B.actual i z (B.plainPathDegree M)+(v:Rat)*B.markedLive M i z-
      (B.slotPrice i z*B.ideal i z (B.plainPathDegree M)+B.spurSlotPrice i z*B.markedNominal M i)) _
    have eq (a b c d : Rat) : a+b-(c+d)=a-c+(b-d) := by grind
    rw [eq]
    exact s
  have out := part.add sums
  rw [show (v:Rat)*(B.pathDegreePrice M z-B.pathSelectedByGuest M z)+
      ((v:Rat)*B.pathSelectedByGuest M z-B.pathTwoPartPlan M z)=
      (v:Rat)*B.pathDegreePrice M z-B.pathTwoPartPlan M z by
    simp only [Rat.sub_eq_add_neg,Rat.mul_add,Rat.mul_neg]; grind] at out
  exact out

end BHPT.AtomPrep.PinMerge.BulkBoard
