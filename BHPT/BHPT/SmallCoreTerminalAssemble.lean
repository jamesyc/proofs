module
public import BHPT.SmallCoreTerminalCrossJoin
public import BHPT.SmallCoreTerminalPairPayment

@[expose] public section

/-! The native global cross ledger comes from its actual first and
second painting algorithms: no assumed no-reverse or exhaustion
property is needed at this composition boundary. -/
namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native ComplementaryFlow BipartiteCopies Prescribed MultiLeaf

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {W : Fin Z.l→Int} (A : CycleChoice W (width n R))
variable (l3 : 3≤Z.l) (used : List (Orientation.Arc (m+1+p))) (room : Z.PanelRoom)

variable (forward backward : Fin Z.l→List (Fin Z.l)) (share : Fin Z.l→Fin Z.l→Nat)
variable (Dir : Directions forward backward)

include Dir in
theorem author_cross
    (comprehensive : ∀ i j,i≠j→j≠cycPred i→j≠cycSucc i→j∈forward i ∨ i∈forward j)
    (tile : ∀ i j,j∈forward i→FirstTile (Z.suffixDemand A l3 used room i)
      (Z.pairAvailable (Z.physicalNoncycle used) i j) (share i j))
    {k : Fin Z.l→Nat} (reserve : ∀ i,(Z.suffixDemand A l3 used room i).Reserve (k i))
    (roomD : ∀ i,mass (backward i) (fun j => share j i)≤k i)
    (firstIds : ∀ i,(((forward i).attach.map
      (fun j => (tile i j.1 j.2).ids)).flatten).Perm ((reserve i).first (mass (backward i) (fun j => share j i)))) :
    Nonempty (Z.TerminalCross A l3 used room) := by
  classical
  let rows i := Classical.choice (author_row Dir tile i (reserve i) (roomD i) (firstIds i))
  let head i := (rows i).head
  refine ⟨⟨head,fun i j => j∈forward i,comprehensive,?_,
    fun i => (rows i).sameGuest,fun i => (rows i).sameTail,?_⟩⟩
  · intro i e
    rcases (rows i).support e with h|h
    · exact h.2
    · exact (Z.physicalNoncycle used).adj_symm h.2
  · intro i j m x y
    have back := (Dir.opposite i j).mp m
    change (rows j).toPaidRow.pays i y x↔_ ∧ ¬(rows i).toPaidRow.pays j x y
    rw [(rows j).backPay i back y x,(rows i).fwdPay j m x y]
    exact (tile i j m).rest_exact j x y

namespace TerminalCross
variable {Z A l3 used room} (Q : Z.TerminalCross A l3 used room)

theorem terminal_names_for (i : Fin Z.l) :
    ((Z.suffixPanel A l3 used room i).terminalRows (Q.headTable i)).map
      (receiptName (Z.suffixPanel A l3 used room i).globalFrames)=
    (List.finRange (Z.suffixPanel A l3 used room i).remainder.length).map (Q.named i) := by
  unfold Panel.terminalRows
  rw [List.map_map]
  rfl

theorem graft_original (i : Fin Z.l) :
    ∃ E : (j : Fin (width n R))→Edge.Embedding ((BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len) j).order (m+1+p),
      (∀ j x,x∈((Z.regRow i).paid.core.frames j).live→
        (E j).toFun x=(Z.regLoc i).toFun (((Z.regRow i).paid.core.frames j).placed.image x)) ∧
      ((Leaf.occurrences (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len)).map (fun a => (Edge.map (E a.1) a.2).val)).Perm
      ((((Edge.graphComplete (width n R)).edges.map Subtype.val).map
        (Z.suffixPanel A l3 used room i).liftName)++
        (Z.suffixPanel A l3 used room i).bill.spent.map Subtype.val++
        (List.finRange (Z.suffixPanel A l3 used room i).remainder.length).map (Q.named i)) := by
  rw [←Q.terminal_names_for i]
  exact (Z.suffixPanel A l3 used room i).graft_terminal (Q.headTable i)

end TerminalCross
end BHPT.SmallCore.Regular.Layout
