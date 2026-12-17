module
public import BHPT.SmallCoreRegularOriginalInventory
public import BHPT.SmallCorePanelTerminalGraft

@[expose] public section

namespace BHPT.SmallCore.Regular.Panel
open SafePairs BlockEligibility SampleFactorial.Tickets MultiLeaf

variable {F : Family b} {δ : Rat} {B : SettledBlock F δ} (A : Panel B v)

/-- Donor-terminal copies with the right side changed to the actual
global donor-tail label. The left and original leaf IDs are unchanged. -/
noncomputable def globalResidual : BipartiteCopies b v A.remainder.length :=
  ⟨(residualGraph B.core.frames A.ledger).left,
    fun i => A.loc.toFun ((residualGraph B.core.frames A.ledger).right i)⟩

/-- Pay every outstanding native donor copy into the actual live
host, respecting earlier special/ordinary contact debits. The
caller supplies the proved per-tail loss and guest band, rather
than a proposed coloring. -/
theorem pay_donor_terminal (earlier : List (Edge v)) (S : List (Fin v))
    (home : ∀ a,A.loc.toFun a∈S) (headPanel : A.heads⊆S)
    (allowed : Fin A.remainder.length→List (Fin v)) (k : Nat)
    (guestBand : ∀ a,A.globalResidual.leftDegree a≤k)
    (tailBand : ∀ x,A.globalResidual.rightDegree x≤k)
    (unique : ∀ e,(allowed e).Nodup) (enough : ∀ e,k≤(allowed e).length)
    (legal : ∀ e y,y∈allowed e→
      (debitForest (Edge.graphComplete v) earlier).Adj (A.globalResidual.right e) y ∧ y∉S) :
    ∃ C : A.globalResidual.LeafBill (debitForest (Edge.graphComplete v) earlier) allowed,
      ∃ T : A.TerminalHeads,T.target=C.head ∧
        (∀ e∈C.spent,e∉earlier ∧ (e.low∈S ∨ e.high∈S)) ∧
        (A.terminalRows T).map (receiptName A.globalFrames)=C.spent.map Subtype.val := by
  let direction (x y : Fin v) := x∈S ∧ y∉S
  obtain ⟨C⟩ := A.globalResidual.pay_leaves (debitForest (Edge.graphComplete v) earlier)
    allowed guestBand tailBand unique enough direction
    (fun x _ h q => q.2 h.1) (fun e y ym =>
      let a := legal e y ym
      ⟨a.1,home _,a.2⟩)
  let T : A.TerminalHeads :=
    ⟨C.head,fun e h => (legal e _ (C.legal e)).2 (by
      obtain ⟨a,eq⟩ := h
      exact eq ▸ home a),
      fun e h => (legal e _ (C.legal e)).2 (headPanel h),
      C.new_guest_label,fun e f names => by
        apply C.physical_injective
        apply Subtype.ext
        exact (Leaf.name_ofDistinct _).trans (names.trans (Leaf.name_ofDistinct _).symm)⟩
  refine ⟨C,T,rfl,?_,?_⟩
  · intro e em
    refine ⟨(mem_debitForest.mp (C.spent_sub em)).2,?_⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp em
    exact (ofDistinct_incident _).elim (fun h => Or.inl (h ▸ home _))
      (fun h => Or.inr (h ▸ home _))
  · unfold terminalRows BipartiteCopies.LeafBill.spent
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro e _
    have tel : tailOf A.globalFrames (A.remainder.get e)=A.globalResidual.right e := by
      exact A.tail_global (A.remainder.get e)
    change Orientation.name (tailOf A.globalFrames (A.remainder.get e),C.head e)=(C.physical e).val
    rw [tel]
    exact (Leaf.name_ofDistinct _).symm

end BHPT.SmallCore.Regular.Panel
