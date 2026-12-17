module
public import BHPT.SmallCoreExceptionalSelectedCellStep

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted

variable {T : Tree} {E : List (Edge w)}
    {Q W cell extraBan : List (Fin w)} {oc core gc cLoss dLoss fLoss floor : Nat}
    {done : List (CoreMove T.order)} {fixed : List (Fin T.order)}
    {P : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) (done.map Prod.fst++fixed)}
    {tag : Fin T.order→Bool} {x r : Fin T.order} {k : Nat}

/-- Real heavy-site step: the minimum among native fresh cell choices
updates the same chronological heavy pair book. Exact current original
placements justify both the no-repeat and pair tests; occupancy counts
pay the physical exclusion cost. -/
theorem choose_measured_heavy_cell
    (B : HeavyPairBook k (Fin w)) (j : Fin k)
    (S : AtStep (oc:=oc) (core:=core) (gc:=gc) (cLoss:=cLoss)
      (dLoss:=dLoss) (fLoss:=fLoss) (Q:=Q) (W:=W) done fixed P tag x r)
    (selected : tag x=true) (apart : ∀ y∈W,y∉Q)
    (subset : cell⊆Q) (nd : cell.Nodup)
    (charge : B.atGuest j⊆(done.map Prod.fst++fixed).map P.image)
    (column row : Nat)
    (rowBound : ∀ i,(B.atGuest i).length≤row)
    (columnBound : ∀ z,(guestAt B z).length≤column)
    (room : floor+(column*(row*row))+extraBan.length+oc+gc+cLoss≤cell.length)
    (positive : 0<floor) (new : x∉done.map Prod.fst++fixed) (load : Fin w→Nat) :
    ∃ a∈centerChoices P x cell (B.pairBan j++extraBan),
    ∃ placed : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E)
           (x::(done.map Prod.fst++fixed)),
    ∃ B' : HeavyPairBook k (Fin w),
      placed.image x=a ∧ (∀ y∈done.map Prod.fst++fixed,placed.image y=P.image y) ∧
      (∀ b∈centerChoices P x cell (B.pairBan j++extraBan),load a≤load b) ∧
      a∈cell ∧ a∉extraBan ∧ B'.atGuest j=a::B.atGuest j ∧
      B'.selected j=a::B.selected j ∧
      (∀ i,i≠j→B'.atGuest i=B.atGuest i ∧ B'.selected i=B.selected i) := by
  have h : ∀ z,((List.finRange k).filter (fun i => decide (z∈B.atGuest i))).length≤column :=
    columnBound
  have size := B.pair_ban_count row column rowBound h j
  have bound : floor+(B.pairBan j++extraBan).length+oc+gc+cLoss≤cell.length := by
    rw [List.length_append]
    omega
  obtain ⟨a,am,least,f,own,keep,here,off⟩ :=
    choose_cell_minimum S selected apart subset nd bound positive new load
  have good := (mem_forestChoices.mp am).2.1
  have no : a∉B.atGuest j := fun h => good (charge h)
  have pair : a∉B.pairBan j := fun h => off (List.mem_append_left _ h)
  let book := B.put j a no pair
  refine ⟨a,am,f,book,own,keep,least,here,fun h => off (List.mem_append_right _ h),?_,?_,?_⟩
  · simp [book,HeavyPairBook.put]
  · simp [book,HeavyPairBook.put]
  · intro i h
    simp [book,HeavyPairBook.put,h]

end BHPT.SmallCore.ExceptionalSelected
