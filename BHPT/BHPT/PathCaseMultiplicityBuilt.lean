module
public import BHPT.AtomBulkFinishDoorInvoice

@[expose] public section

/-! Equip the existing Stage A built object with the actual paid
witness. This never calls an existence theorem to choose again. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c) (M : B.Changes)
variable {cap : Nat} {keep : NativePort v g→Bool} {tests : List (BulkWatch B.job)} {η : Rat}
variable {A : State (atomChoiceHypergraph ((B.policyAt M false).live B.status B.tape))}
variable (receipt : BulkReceipt ((B.policyAt M false).live B.status B.tape)
    ((B.policyAt M true).live B.status B.tape) A cap)

noncomputable def built_from_receipt
    (own : B.paint.PrivateInk B.ink)
    (bits : ∀ a,(B.status a).protectedBit= !(keep a))
    (watch : ∀ W∈tests,Box (W.cost receipt.paid.choices-B.watchMean M W) (η*(v:Rat))) :
    B.Built M keep tests η := by
  have main := policy_inked B.cell M false
  have aux := policy_inked B.cell M true
  exact ⟨receipt.paid,watch,
    fun m=>receipt.guarded_slot own main aux bits m,
    fun m=>receipt.guarded_edge own main aux bits m,
    fun m=>receipt.no_terminal_slot own main aux m,
    fun m=>receipt.no_terminal_edge own main aux m,
    fun _ m=>receipt.from_either m⟩

end BHPT.AtomPrep.PinMerge.BulkBoard
