module
public import BHPT.PhysicalPriorBound
public import BHPT.TerminalOrdinaryIdeal

@[expose] public section

/-! Actual ordinary edge stock on saturated input, with the
skeleton and fresh direct-link shortfall debited exactly once. -/
namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape

open PinMerge Binary Coins Nibble PinColor
variable {v g K n : Nat} {F : Family g} {U D : AtomDecomposition F K} {R : D.Expansion}
variable {X : U.Scaffold v} {J : TipBook R X n}
variable {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)


open FamilyAnchorState BulkBoard

include T in
theorem saturated_inventory (I : D.Installed v) (sat : totalEdges F=hostBudget n) :
    (C.stock-C.leaf)*(n:Rat)*(v:Rat)=(normalCount (J:=J) R:Rat)+(D.prior.length:Rat)-
      ((X.hub.map HubPlacement.pins).sum:Rat) := by
  have all := native_edge_inventory (J:=J) I
  rw [sat,hostBudget,←show v=hostOrder n from J.order] at all
  have count := congrArg Nat.cast (α:=Nat) (β:=Rat) all
  simp only [Rat.natCast_add,Rat.natCast_mul] at count
  rw [T.amount] at count
  let U := ((X.hub.map HubPlacement.pins).sum:Rat)
  have N := Rat.mul_inv_cancel (n:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr J.n0))
  have V := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr J.v0))
  have e : C.stock*(n:Rat)*(v:Rat)=(n:Rat)*(v:Rat)-U := by
    rw [T.stock]
    change (1-(v:Rat)⁻¹*((n:Rat)⁻¹*U))*(n:Rat)*(v:Rat)=_
    have p : (v:Rat)⁻¹*((n:Rat)⁻¹*U)*(n:Rat)*(v:Rat)=U := by
      calc
        _ = ((n:Rat)*(n:Rat)⁻¹)*((v:Rat)*(v:Rat)⁻¹)*U := by grind
        _ = _ := by rw [N,V,Rat.one_mul,Rat.one_mul]
    grind
  change _=_+_ - U
  grind

include T in
theorem saturated_lower_stock {Z : List (Fin v)} {r : Nat}
    (O : ActualHubAllocation X.hub (X.actualPinPool Z r))
    (Y : NativeAnchorState D v (X.oldSlots O) (X.oldEdges O))
    (sat : totalEdges F=hostBudget n) (done : Y.cur.done)
    {reach pair load charge : Nat} (status : Y.ShortReady X.hub reach pair load charge)
    (s : Nat) (small : ∀ i,(U i).skeleton.length≤s) :
    2*((C.stock-C.leaf)*(n:Rat)*(v:Rat))≤
      2*(normalCount (J:=J) R:Rat)+(v:Rat)*((X.columnCap*s+load+charge:Nat):Rat) := by
  rw [T.saturated_inventory (Y.install J.sound done) sat]
  have bound := Rat.natCast_le_natCast.mpr (X.prior_physical_cost O Y J.sound done status s small)
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at bound ⊢
  grind

omit T in
theorem inventory_ordinary {c : Nat} (G : BulkBoard R v c) :
    (normalCount (J:=J) R:Rat) = G.ordinaryEdges := by
  rw [normal_count_table (J:=J) G.label G.slots G.edges,Orientation.series_map,
    cast_sum_nat,List.map_map]
  rfl

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
