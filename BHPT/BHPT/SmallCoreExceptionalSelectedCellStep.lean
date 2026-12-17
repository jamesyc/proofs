module
public import BHPT.SmallCoreAssistedChronology
public import BHPT.SmallCoreGreedyRealize
public import BHPT.SmallCoreExceptionalHeavyCounts

@[expose] public section

namespace BHPT.SmallCore.Assisted
open RegularGreedy

theorem targetsInto_subLength (E : List (Edge w)) {cell Q : List (Fin w)}
    (sub : cell⊆Q) (x : Fin w) :
    (targetsInto E cell x).length≤(targetsInto E Q x).length := by
  have eq : targetsInto E cell x=(targetsInto E Q x).filter (fun y => decide (y∈cell)) := by
    unfold targetsInto
    rw [List.filter_filter]
    apply List.filter_congr
    intro a _
    by_cases h : a∈cell
    · simp [h,sub h]
    · simp [h]
  rw [eq]
  exact List.length_filter_le _ _

theorem occupied_subLength {T : Tree} {H : Graph w} {L : List (Fin T.order)}
    (f : PartialEmbedding T.graph H L) {cell Q : List (Fin w)} (sub : cell⊆Q) :
    (centerOccupied f cell).length≤(centerOccupied f Q).length := by
  have eq : centerOccupied f cell=(centerOccupied f Q).filter (fun y => decide (y∈cell)) := by
    unfold centerOccupied
    rw [List.filter_filter]
    apply List.filter_congr
    intro a _
    by_cases h : a∈cell
    · simp [h,sub h]
    · simp [h]
  rw [eq]
  exact List.length_filter_le _ _

variable {T : Tree} {E : List (Edge w)}
    {Q W cell ban : List (Fin w)} {oc core gc cLoss dLoss fLoss floor : Nat}
    {done : List (CoreMove T.order)} {fixed : List (Fin T.order)}
    {P : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) (done.map Prod.fst++fixed)}
    {tag : Fin T.order→Bool} {x r : Fin T.order}

/-- The whole eligible set in the *current assigned cell* keeps its
guaranteed size, even though earlier selected sites were allowed to use
other cells. The only parent exclusion is from the real previous donor. -/
theorem center_room_in_cell (S : AtStep (oc:=oc) (core:=core) (gc:=gc) (cLoss:=cLoss)
    (dLoss:=dLoss) (fLoss:=fLoss) (Q:=Q) (W:=W) done fixed P tag x r)
    (selected : tag x=true) (apart : ∀ y∈W,y∉Q)
    (subset : cell⊆Q) (nd : cell.Nodup) (room : floor+ban.length+oc+gc+cLoss≤cell.length) :
    floor≤(centerChoices P x cell ban).length := by
  let prev := visibleNeighbors (T:=T) (old:=done.map Prod.fst) x
  have cnt : prev.length≤1 := prev_nbr_single T r x _ S.doneND S.before
  have empt : visibleNeighbors (T:=T) (old:=fixed) x=[] :=
    List.eq_nil_iff_forall_not_mem.mpr (fun u h =>
      S.fixedApart selected u (visible_neighbors_iff.mp h).1 (visible_neighbors_iff.mp h).2)
  have fee : (donorContactLoss P cell x).length≤cLoss := by
    rw [donor_contact_cost,visible_neighbors_append,empt,List.append_nil]
    have each (u : Fin T.order) (h : u∈prev) : (targetsInto E cell (P.image u)).length≤cLoss := by
      have adj := visible_neighbors_iff.mp h
      have d := ((roster_split done u).mp adj.1).resolve_left
        (fun h => S.centerApart selected u (S.markerTrue u h) adj.2)
      exact Nat.le_trans (targetsInto_subLength E subset _) (S.toQ _ (S.donor u d))
    have hMass := DegreeLedger.sum_map_le prev (fun u => (targetsInto E cell (P.image u)).length)
      (fun _ => cLoss) each
    change mass prev _≤mass prev _ at hMass
    rw [mass_const] at hMass
    exact Nat.le_trans hMass (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left cLoss cnt)
  have occ := Nat.le_trans (occupied_subLength P subset) (image_occ_core P Q W apart S.donor S.center)
  apply donor_choice_bound P x cell ban nd (fun _ _ _ _ _ h => Graph.adj_complete.mpr h) floor
  have gcEq := S.fCount
  have h := S.cCount
  omega

/-- A concrete legal selected placement, choosing a literal minimum
among all legal labels in its assigned cell. This can be combined with
the measured heavy-pair ban and cannot exploit a restricted subset. -/
theorem choose_cell_minimum (S : AtStep (oc:=oc) (core:=core) (gc:=gc) (cLoss:=cLoss)
    (dLoss:=dLoss) (fLoss:=fLoss) (Q:=Q) (W:=W) done fixed P tag x r)
    (selected : tag x=true) (apart : ∀ y∈W,y∉Q)
    (subset : cell⊆Q) (nd : cell.Nodup)
    (room : floor+ban.length+oc+gc+cLoss≤cell.length) (positive : 0<floor)
    (new : x∉done.map Prod.fst++fixed) (load : Fin w→Nat) :
    ∃ a∈centerChoices P x cell ban,
      (∀ b∈centerChoices P x cell ban,load a≤load b) ∧
      ∃ placed : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E)
           (x::(done.map Prod.fst++fixed)),
        placed.image x=a ∧ (∀ y∈done.map Prod.fst++fixed,placed.image y=P.image y) ∧
        a∈cell ∧ a∉ban := by
  have h := center_room_in_cell S selected apart subset nd room
  obtain ⟨a,am,minimum⟩ := finite_minimum _ (Nat.lt_of_lt_of_le positive h) load
  exact ⟨a,am,minimum,place_center P x new am⟩

end BHPT.SmallCore.Assisted
