module
public import BHPT.SmallCoreAssistedExactRates

@[expose] public section

namespace BHPT.SmallCore.Assisted

def targetsInto (E : List (Edge w)) (R : List (Fin w)) (a : Fin w) : List (Fin w) :=
  (debitTargets E a).filter (fun y => decide (y∈R))

theorem old_target_into {E : List (Edge w)} {R : List (Fin w)} {x y : Fin w}
    (old : Orientation.name (x,y)∈E.map Subtype.val) (ym : y∈R) : y∈targetsInto E R x :=
  List.mem_filter.mpr ⟨incident_target old,decide_eq_true ym⟩

theorem target_into_append (E F : List (Edge w)) (R : List (Fin w)) (x : Fin w) :
    targetsInto (E++F) R x=targetsInto E R x++targetsInto F R x := by
  rw [targetsInto,debit_targets_add,List.filter_append]
  rfl

variable {T : Tree} {old : List (Fin T.order)} {B : Graph w} {E : List (Edge w)}
  (P : PartialEmbedding T.graph (debitForest B E) old)

noncomputable def visibleNeighbors (x : Fin T.order) : List (Fin T.order) := by
  classical
  exact old.filter (fun u => decide (T.graph.Adj x u))

theorem visible_neighbors_iff {x u : Fin T.order} :
    u∈visibleNeighbors (old:=old) (T:=T) x↔u∈old ∧ T.graph.Adj x u := by
  classical simp [visibleNeighbors]

/-- Real previous host contacts lost at the current donor insertion.
Prior neighbors are original vertices witnessed by the actual partial
embedding. Whole-block and weighted busy-set masks are separate. -/
noncomputable def donorContactLoss (R : List (Fin w)) (x : Fin T.order) : List (Fin w) :=
  (visibleNeighbors (old:=old) (T:=T) x).flatMap (fun u => targetsInto E R (P.image u))

theorem donor_choice_bound (x : Fin T.order) (R banned : List (Fin w)) (nd : R.Nodup)
    (complete : ∀ a∈R,∀ u∈old,T.graph.Adj x u→a≠P.image u→B.Adj a (P.image u))
    (floor : Nat)
    (room : floor+banned.length+(centerOccupied P R).length+
      (donorContactLoss P R x).length≤R.length) :
    floor≤(centerChoices P x R banned).length := by
  let blocked := banned++centerOccupied P R++donorContactLoss P R x
  have cut := maskForest_length (R:=R) (banned:=blocked) nd
  have listed : maskForest R blocked⊆centerChoices P x R banned := by
    intro a am
    obtain ⟨inR,no⟩ := mem_maskForest.mp am
    have noOld : a∉old.map P.image := fun h => no (List.mem_append_left _
      (List.mem_append_right _ (List.mem_filter.mpr ⟨h,decide_eq_true inR⟩)))
    have safe : a∉banned := fun h => no (List.mem_append_left _ (List.mem_append_left _ h))
    refine mem_forestChoices.mpr ⟨mem_maskForest.mpr ⟨inR,safe⟩,noOld,?_⟩
    intro u um xu
    have ne : a≠P.image u := fun e => noOld (List.mem_map.mpr ⟨u,um,e.symm⟩)
    have oldEdge := complete a inR u um xu ne
    have native := Graph.mem_edge_of_adj ne oldEdge
    have new : Edge.ofDistinct a (P.image u) ne∉E := by
      intro h
      have hit : a∈targetsInto E R (P.image u) := old_target_into
        (List.mem_map.mpr ⟨_,h,(Leaf.name_ofDistinct ne).trans
          (Orientation.name_swap (a,P.image u)).symm⟩) inR
      exact no (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨u,visible_neighbors_iff.mpr ⟨um,xu⟩,hit⟩))
    have second := other_is_endpoint a (Edge.ofDistinct a (P.image u) ne)
    exact edge_from_both _ (mem_debitForest.mpr ⟨native,new⟩)
      (ofDistinct_incident ne) (by simpa only [other_ofDistinct ne] using second) ne
  have keeps := (maskForest_nodup (banned:=blocked) nd).length_le_of_subset listed
  have price : blocked.length=banned.length+(centerOccupied P R).length+(donorContactLoss P R x).length := by
    simp [blocked,Nat.add_assoc]
  rw [price] at cut
  omega

theorem donor_contact_cost (x : Fin T.order) (R : List (Fin w)) :
    (donorContactLoss P R x).length=
      mass (visibleNeighbors (T:=T) (old:=old) x) (fun u => (targetsInto E R (P.image u)).length) := by
  simp [donorContactLoss,List.length_flatMap,mass]

/-- This is the native donor step in the common complete host. Its
whole-row and weighted bans are compiled as lists; all hidden already
used edges are counted only in their actual donor-address incidence. -/
theorem choose_donor (x : Fin T.order) (new : x∉old) (R banned : List (Fin w))
    (nd : R.Nodup) (complete : ∀ a∈R,∀ u∈old,T.graph.Adj x u→a≠P.image u→B.Adj a (P.image u))
    (room : 1+banned.length+(centerOccupied P R).length+(donorContactLoss P R x).length≤R.length) :
    ∃ a∈centerChoices P x R banned,∃ P' : PartialEmbedding T.graph (debitForest B E) (x::old),
      P'.image x=a ∧ (∀ y∈old,P'.image y=P.image y) ∧ a∈R ∧ a∉banned := by
  have count := donor_choice_bound P x R banned nd complete 1 room
  cases ready : centerChoices P x R banned with
  | nil => simp [ready] at count
  | cons a L =>
    have am : a∈centerChoices P x R banned := ready ▸ List.mem_cons_self
    exact ⟨a,List.mem_cons_self,place_center P x new am⟩

end BHPT.SmallCore.Assisted
