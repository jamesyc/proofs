module
public import BHPT.AtomBulkFinishDoorInvoice

@[expose] public section

/-! # Ordinary S payment from the source and stock ledgers

All outstanding inequalities compare the posted scalar prices (not
actual matching marginals) to the available stock.  The interior
pressure uses both oriented roles; neither role has been counted
twice.  The positive upper bounds require no proximity debit. -/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

namespace BulkBoard
variable (B : BulkBoard R v c)


open PinColor
variable {C h n d b t : Nat} {u η e : Rat}

theorem occupancy_plain (i : Fin g) (y : Fin v) :
    B.occupation B.noChanges i y=B.actual i y (fun _ _ => 1) := by
  rw [B.ordinary_slot,B.program.slot_ledger,occupation,B.basic]
  rfl

noncomputable def room (e : Rat) (i : Fin g) (y : Fin v) :=
  B.slotPrice i y*B.ideal i y (fun _ _ => 1)+B.debit (B.census i y _ B.plain_coeffs) e

noncomputable def paired (e : Rat) (f : Edge v) (i : Fin g) :=
  B.edgePrice i f.low f.high*B.wanted i f.low f.high+
    (B.debit (B.inner i f.low f.high) e+B.debit (B.inner i f.high f.low) e)

theorem slot_from_price (cost : D.Costed w v limit) (within : (F i).order≤v)
    (early : B.Earlier) (pos : 0<v) (y : Fin v)
    (paid : (B.census i y _ B.plain_coeffs).Banked e) (fits : B.room e i y≤(v:Rat)) :
    B.occupation B.noChanges i y≤1 := by
  have q := (B.slot_bill early cost within y _ B.plain_coeffs paid).upper
    (fun _ _ _ => by decide)
  rw [B.occupancy_plain]
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr pos)
  rw [Rat.one_mul,Rat.mul_comm]
  exact Rat.le_trans ((show ∀ a b c : Rat,a-b≤c→a≤b+c by intros;grind) _ _ _ q) fits

theorem complete_plain {keep : NativePort v g→Bool}
    (bits : ∀ a,(B.status a).protectedBit= !(keep a))
    (tests : List (BulkWatch B.job)) (ready : B.Ready B.noChanges C h n d b t u η tests)
    (early : B.Earlier) (cost : D.Costed w v limit) (within : ∀ i,(F i).order≤v)
    (slots : ∀ i y,(B.census i y _ B.plain_coeffs).Banked e)
    (pairs : ∀ i y z,y≠z→(B.inner i y z).Banked e)
    (singleBudget : ∀ i y,B.room e i y≤(v:Rat))
    (edgeBudget : ∀ f,B.balance f (B.paired e f)≤(v:Rat)^2) :
    Nonempty (B.Built B.noChanges keep tests η) := by
  apply B.settle B.noChanges bits tests ready
  · intro i y
    exact B.slot_from_price cost (within i) early ready.pos y (slots i y) (singleBudget i y)
  intro f
  apply B.capacity_of_bill B.noChanges cost B.current_plain ready.pos f _ _ (edgeBudget f)
  intro i
  have ne : f.low≠f.high := fun h => Nat.ne_of_lt f.property (congrArg Fin.val h)
  rw [B.inward_plain,B.inward_plain]
  exact B.actual_inside cost (within i) _ _ (pairs i _ _ ne) (pairs i _ _ (Ne.symm ne))

end BulkBoard
end BHPT.AtomPrep.PinMerge
