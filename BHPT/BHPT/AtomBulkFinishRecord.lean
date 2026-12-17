module
public import BHPT.AtomBulkFinishHeard

@[expose] public section

/-! # Deliver all reached row estimates simultaneously
This conclusion depends on a score receipt for a deterministic,
typed menu. There is no further row-wise concentration assumption. -/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

open FamilyAnchorState FamilyAnchorState.NativeAnchorRun
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : D.Sound}
variable {A Z : NativeAnchorState D v O E} {W : List (Fin g)} {tr : Trace v}

open AtomDecomposition
variable {C err : Rat} {L : Fin g→Nat} {exp : Nat} {price : Rat}

variable {B : BulkBoard R v c}

open BulkSnapshot
namespace BulkBoard
variable (B : BulkBoard R v c)
    {r d j k l : Nat} {P : NativeAnchorPaint v g c}
    {s a δ e : Rat} {z : Fin v}

def quoteCost (v : Nat) (C α δ e : Rat) (d j k l : Nat) (p : Rat) :=
  frame v C (α^3) (fullError v C δ e j k) (registerError C α δ e) d (j+3*k) l p

theorem full_prices {J : List (BulkWriter v B.p)}
    {H : BulkSnapshot B.paint P B.ink.ordinaryEdge s C a}
    (seen : H.Heard B.geometry r z J K B.amp δ e B.status B.tape)
    (norm : anchorSum P.base=(v:Rat))
    (listed : ∀ t,(⟨(B.cell t).source,(B.cell t).trials⟩ : BulkWriter v B.p)∈J)
    (active : ∀ x y,y∉B.gate.banned (.inl x)→P.queryEdge x y=true)
    (slot : anchorReject (P.staticSlot i)≤j) (edge : ∀ x,anchorReject (P.queryEdge x)≤k)
    (cap : ∀ x,(B.gate.banned (.inl x)).length≤l)
    (room : fullError v C δ e j k*(v:Rat)+(d:Rat)*C^4≤(v:Rat)/2) :
    B.AllRows P r d i p (quoteCost v C B.amp δ e d j k l p) :=
  B.all_rows seen.screens listed active slot edge cap room
    (fun Y two good => seen.whole i Y two good norm slot edge)

end BulkBoard
end BHPT.AtomPrep.PinMerge
