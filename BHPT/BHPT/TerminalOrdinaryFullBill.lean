module
public import BHPT.TerminalOrdinaryDefect
public import BHPT.TerminalOrdinarySettled
public import BHPT.TerminalOrdinaryScaffold

@[expose] public section

/-! Make the exact outstanding §6(E) input visible. The signed
source loss is charged once, not a separate guessed error per port. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern AtomDecomposition Decomp
variable {v g c K w n a D₀ : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g→Nat} (H : BulkBoard R v c)
    {b M : Rat} {P : LoadProfile v}

theorem paid_primary_contact (cost : D.Costed w v limit) (y : Fin v)
    (debit : Rat)
    (signed : H.sourcePlan (fun _ => 1) y/(v:Rat)-debit≤H.primaryCount y) :
    H.sourcePlan (fun _ => 1) y/(v:Rat)-debit≤(H.contacts y:Rat) := by
  exact Rat.le_trans signed (show H.primaryCount y≤(H.contacts y:Rat) from by
    have h := (H.primary_gap cost y).1
    grind)

theorem degree_full_bill (cost : D.Costed w v limit) (valid : ∀ i,(D i).Sound)
    (within : ∀ i,(F i).order≤v) (y : Fin v)
    (X : U.Scaffold v)
    (palette : H.sparse=X.scaffoldPalette) (roster : H.bank.roster=X.hub)
    (book : RosterJointBook X.hub n a b M P)
    (degree : ∀ x,(rosterIncidence X.hub (.inl x)).length≤D₀)
    (regular : book.RegularSources) (stock : 0<P.stock) (b0 : 0<b) (b1 : b≤1) (m1 : 1≤M)
    (src : Fin D.jobs.length→Option (Fin v))
    (owned : ∀ j,src j=none ∨ ∃ h∈X.hub,src j=some h.site ∧ h.guest=(H.job j).guest)
    (laws : ∀ j,(H.cell j).source=book.cutLaw (Nat.zero_lt_of_lt y.isLt) b0 b1 m1 (src j))
    (W amp : Nat) (W0 : 0<W) (ampCap : H.amp≤(amp:Rat))
    (size : 3*W*amp*((X.bound.fixedDegree+1)^H.reach+X.columnCap)≤v)
    (sourceFee colorFee e η : Rat) (kk : Nat)
    (source : H.sourcePlan (fun _ => 1) y/(v:Rat)-sourceFee≤H.primaryCount y)
    (color : H.uncoloredDegree y-H.degreeErase y-((v:Rat)*(v:Rat))*colorFee≤H.incidentPlan y)
    (actual : Rat) (paid : H.degreeFloor e η kk y≤actual) :
    (H.ordinaryEdges-linkCharge D)*(2*anchorSum (fun z => book.residual y z/P.stock))/
      ((v:Rat)*(v:Rat)) -
      ((6/P.stock)*((a*D₀:Nat):Rat) + sourceFee + (v:Rat)/(W:Rat) +
        (v:Rat)*colorFee + H.degreeCost e kk y/(v:Rat)+η*(v:Rat))
      ≤ actual := by
  let q := fun z => book.residual y z/P.stock
  let v' := (v:Rat)
  let L := (H.ordinaryEdges-linkCharge D)*(2*anchorSum q)
  let s := H.sourcePlan (fun _ => 1) y
  let debit := (6/P.stock)*((a*D₀:Nat):Rat)
  have er := H.scaffold_erase_scaled X palette roster cost within y W amp W0 ampCap size
  have ideal := H.uncolored_roster_loss cost valid within y book degree regular stock b0 b1 m1 src owned laws
  change L-(6/P.stock)*v'*v'*((a*D₀:Nat):Rat)≤v'*(H.uncoloredDegree y+s) at ideal
  have ee : (6/P.stock)*v'*v'*((a*D₀:Nat):Rat)=v'*v'*debit := by unfold debit;grind
  rw [ee] at ideal
  have ct := H.paid_primary_contact cost y sourceFee source
  change s/v'-sourceFee≤(H.contacts y:Rat) at ct
  have pos : 0<v' := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt)
  have p0 := Rat.le_of_lt pos
  have u1 := Rat.div_mul_cancel (a:=L) (Rat.ne_of_gt pos)
  have u2 := Rat.div_mul_cancel (a:=s) (Rat.ne_of_gt pos)
  have u3 := Rat.div_mul_cancel (a:=H.degreeErase y) (Rat.ne_of_gt pos)
  have u4 := Rat.div_mul_cancel (a:=H.degreeCost e kk y) (Rat.ne_of_gt pos)
  have mp := Rat.mul_le_mul_of_nonneg_right ct p0
  have ep := Rat.mul_le_mul_of_nonneg_right er p0
  unfold degreeFloor at paid
  have dp := Rat.mul_le_mul_of_nonneg_right paid p0
  have u5 := Rat.div_mul_cancel (a:=H.incidentPlan y-H.degreeCost e kk y) (Rat.ne_of_gt pos)
  have idiv : L/v'-v'*debit≤H.uncoloredDegree y+s := by
    apply Rat.le_of_mul_le_mul_right _ pos
    grind
  have norm : L/(v'*v')*v'=L/v' := by
    rw [Rat.div_def,Rat.inv_mul_rev,Rat.div_def]
    have can := Rat.mul_inv_cancel _ (Rat.ne_of_gt pos)
    grind
  apply Rat.le_of_mul_le_mul_right _ pos
  change (L/(v'*v') - (debit + sourceFee + v'/(W:Rat) + v'*colorFee +
    H.degreeCost e kk y/v' + η*v'))*v'≤actual*v'
  grind

end BHPT.AtomPrep.PinMerge.BulkBoard
