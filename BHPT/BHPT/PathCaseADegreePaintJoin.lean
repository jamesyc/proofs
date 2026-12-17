module
public import BHPT.PathCaseADegreeBankCost
public import BHPT.PathCaseALiveDegree

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition PinColor

variable {v g c K w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g→Nat} (B : BulkBoard R v c) (M : B.Changes)

/-- One quantitative native P1 residual fee. The named source and paint
readings settle only on their original selected timelines; this formula
combines them without splitting off the marked or blocked rows. -/
noncomputable def pathBankBudget (A : U.Scaffold v) (cap : Nat) (d s : Rat) : Rat :=
    (g:Rat)*d + (B.floor⁻¹*(B.floor⁻¹*B.amp))*(2*cap:Nat) +
      B.pathRoleError*((g:Rat)*(3*(v:Rat))) +
      s⁻¹*((3*cap:Nat)+(3*(v:Rat))*(((A.bound.fixedDegree+1)^B.reach+A.columnCap:Nat):Rat))

noncomputable def pathPaintBudget (A : U.Scaffold v) (cap W : Nat) (d s sourceFee slotRate : Rat) : Rat :=
  sourceFee+(v:Rat)/(W:Rat)+(slotRate+12*B.pathRoleError)*(v:Rat)+
    B.pathBankBudget A cap d s/(v:Rat)

theorem path_paint_fee_quote (early : B.Earlier) (cost : D.Costed w v limit)
    (within : ∀ i,(F i).order≤v) (few : g≤2*v) (dom : D.Recrop U) (A : U.Scaffold v)
    (palette : B.sparse=A.scaffoldPalette) (roster : B.bank.roster=A.hub)
    {cap : Nat} (capture : U.SmallCapture B.radius cap B.label) (thin : B.Sparse)
    (W E : Nat) (W0 : 0<W) (amp : B.amp≤(E:Rat))
    (size : 3*W*E*((A.bound.fixedDegree+1)^B.reach+A.columnCap)≤v)
    (loose : ∀ a,(B.cell a).Loose (M a))
    (live : B.Current M)
    (markLeaf : ∀ a x,B.tagged M a x=true→localDegree (B.job a) x=1)
    (role0 : 0≤B.pathRoleError) (y : Fin v)
    (e d s : Rat) (sp : 0<s) (floor : ∀ i,s≤B.paint.density (guestSlotPort i y,B.ink.ordinarySlot))
    (plain : ∀ i,B.debit (B.census i y _ B.plain_coeffs) e≤d)
    (banked : ∀ i,(B.census i y (B.plainPathDegree M) (B.plain_path_coeffs M)).Banked e)
    (sourceFee slotRate : Rat)
    (source : B.sourcePlan (fun _=>1) y/(v:Rat)-sourceFee≤B.primaryCount y)
    (paint : Box (B.pathTwoPartPlan M y-(B.pathOrdinaryNominal M y-B.pathDegreeErase M y))
      (((v:Rat)*(v:Rat))*slotRate)) :
    (B.pathOrdinaryNominal M y+B.sourcePlan (fun _=>1) y)/(v:Rat) -
      B.pathPaintBudget A cap W d s sourceFee slotRate≤(B.contacts y:Rat)+B.pathDegreePrice M y := by
  have cost₀ : B.pathTwoPartFee M e y≤B.pathBankBudget A cap d s :=
    B.path_two_part_fee_global M early cost within dom A palette roster capture thin y e d s sp floor role0 plain
  have bill := B.fractional_degree_plan M live loose markLeaf role0 early cost within e y banked
  exact B.live_degree_quote M y cost within few A palette roster W E W0 amp size role0
    sourceFee slotRate (B.pathBankBudget A cap d s) source paint (bill.weaken (rat_add_le Rat.le_refl cost₀))

end BHPT.AtomPrep.PinMerge.BulkBoard
