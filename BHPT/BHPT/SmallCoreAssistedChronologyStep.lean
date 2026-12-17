module
public import BHPT.SmallCoreAssistedRooted

@[expose] public section

namespace BHPT.SmallCore.Assisted

variable {T : Tree} {w : Nat}
variable {E : List (Edge w)}

structure Room (Q W qBan wBan : List (Fin w)) (floor oc core fixed : Nat)
    (cLoss dLoss fixedLoss : Nat) : Prop where
  cRoom : floor+qBan.length+oc+fixed+cLoss≤Q.length
  dRoom : 1+wBan.length+core+fixed+dLoss+fixed*fixedLoss≤W.length
  disjoint : ∀ a∈W,a∉Q
  qNodup : Q.Nodup
  wNodup : W.Nodup

/-- Distinguish all fixed sites (the injection debit) from fixed
neighbors of this original move (the edge-contact debit). -/
structure VisibleRoom (Q W qBan wBan : List (Fin w)) (floor oc core fixed : Nat)
    (cLoss dLoss fixedLoss visible : Nat) : Prop where
  cRoom : floor+qBan.length+oc+fixed+cLoss≤Q.length
  dRoom : 1+wBan.length+core+fixed+dLoss+visible*fixedLoss≤W.length
  disjoint : ∀ a∈W,a∉Q
  qNodup : Q.Nodup
  wNodup : W.Nodup

theorem Room.visible {Q W qBan wBan : List (Fin w)} {floor oc core fixed cLoss dLoss fLoss : Nat}
    (N : Room Q W qBan wBan floor oc core fixed cLoss dLoss fLoss) :
    VisibleRoom Q W qBan wBan floor oc core fixed cLoss dLoss fLoss fixed :=
  ⟨N.cRoom,N.dRoom,N.disjoint,N.qNodup,N.wNodup⟩

variable {Q W qBan wBan : List (Fin w)} {floor oc core gc cLoss dLoss fLoss : Nat}
variable {vVis : Nat}
variable (N : VisibleRoom Q W qBan wBan floor oc core gc cLoss dLoss fLoss vVis)

structure AtStep (done : List (CoreMove T.order)) (fixed : List (Fin T.order))
    (P : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) (done.map Prod.fst++fixed))
    (marker : Fin T.order→Bool) (x root : Fin T.order) : Prop where
  doneND : (done.map Prod.fst).Nodup
  before : ∀ u∈done.map Prod.fst,T.graph.depth root u≤T.graph.depth root x
  markerTrue : ∀ u∈sampled done,marker u=true
  center : ∀ u∈sampled done,P.image u∈Q
  donor : ∀ u∈donorSites done,P.image u∈W
  cCount : (sampled done).length≤oc
  dCount : done.length≤core
  fCount : fixed.length=gc
  toQ : ∀ y∈W,(targetsInto E Q y).length≤cLoss
  toW₀ : ∀ y∈W,(targetsInto E W y).length≤dLoss
  toW₁ : ∀ y∈Q,(targetsInto E W y).length≤dLoss
  guardW : ∀ u∈fixed,(targetsInto E W (P.image u)).length≤fLoss
  fixedApart : marker x=true→∀ u∈fixed,¬T.graph.Adj x u
  centerApart : marker x=true→∀ u,marker u=true→¬T.graph.Adj x u

variable {done : List (CoreMove T.order)} {fixed : List (Fin T.order)}
variable {P : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) (done.map Prod.fst++fixed)}
variable {marker : Fin T.order→Bool} {x root : Fin T.order}

include N

theorem actual_center_visible_room (S : AtStep (oc:=oc) (core:=core) (gc:=gc) (cLoss:=cLoss)
      (dLoss:=dLoss) (fLoss:=fLoss) (Q:=Q) (W:=W) done fixed P marker x root)
    (xcenter : marker x=true) : floor≤(centerChoices P x Q qBan).length := by
  let D := visibleNeighbors (T:=T) (old:=done.map Prod.fst) x
  have cnt : D.length≤1 := prev_nbr_single T root x _ S.doneND S.before
  have empt : visibleNeighbors (T:=T) (old:=fixed) x=[] :=
    List.eq_nil_iff_forall_not_mem.mpr (fun u h =>
      S.fixedApart xcenter u (visible_neighbors_iff.mp h).1 (visible_neighbors_iff.mp h).2)
  have cost : (donorContactLoss P Q x).length≤cLoss := by
    rw [donor_contact_cost,visible_neighbors_append,empt,List.append_nil]
    have each (u : Fin T.order) (um : u∈D) : (targetsInto E Q (P.image u)).length≤cLoss := by
      have nbr := visible_neighbors_iff.mp um
      have side := roster_split done u |>.mp nbr.1
      have isDonor := side.resolve_left (fun hc => S.centerApart xcenter u (S.markerTrue u hc) nbr.2)
      exact S.toQ _ (S.donor u isDonor)
    have sum : mass D (fun u => (targetsInto E Q (P.image u)).length)≤mass D (fun _ => cLoss) :=
      DegreeLedger.sum_map_le D _ _ each
    rw [show mass D (fun _ => cLoss)=cLoss*D.length from mass_const D cLoss] at sum
    change mass D (fun u => (targetsInto E Q (P.image u)).length)≤cLoss
    have le := Nat.mul_le_mul_left cLoss cnt
    omega
  have occupied := image_occ_core P Q W N.disjoint S.donor S.center
  apply donor_choice_bound P x Q qBan N.qNodup (fun _ _ _ _ _ ne => Graph.adj_complete.mpr ne) floor
  have r := N.cRoom
  have hc := S.cCount
  have g := S.fCount
  omega

theorem actual_donor_visible_room (S : AtStep (oc:=oc) (core:=core) (gc:=gc) (cLoss:=cLoss)
      (dLoss:=dLoss) (fLoss:=fLoss) (Q:=Q) (W:=W) done fixed P marker x root)
    (visible : (visibleNeighbors (T:=T) (old:=fixed) x).length≤vVis) :
    1≤(centerChoices P x W wBan).length := by
  let D := visibleNeighbors (T:=T) (old:=done.map Prod.fst) x
  let F := visibleNeighbors (T:=T) (old:=fixed) x
  have dl : D.length≤1 := prev_nbr_single T root x _ S.doneND S.before
  have cost : (donorContactLoss P W x).length≤dLoss+vVis*fLoss := by
    rw [donor_contact_cost,visible_neighbors_append]
    have sumEq := (show mass (D++F) (fun u => (targetsInto E W (P.image u)).length)=_
      from by
        rw [show mass (D++F) (fun u => (targetsInto E W (P.image u)).length)=
            mass D (fun u => (targetsInto E W (P.image u)).length)+
              mass F (fun u => (targetsInto E W (P.image u)).length) from by
          unfold mass; rw [List.map_append,List.sum_append]])
    change mass (D++F) (fun u => (targetsInto E W (P.image u)).length)≤_
    rw [sumEq]
    have dEach (u : Fin T.order) (um : u∈D) : (targetsInto E W (P.image u)).length≤dLoss := by
      have nbr := visible_neighbors_iff.mp um
      rcases (roster_split done u).mp nbr.1 with c|d
      · exact S.toW₁ _ (S.center u c)
      · exact S.toW₀ _ (S.donor u d)
    have fEach (u : Fin T.order) (um : u∈F) : (targetsInto E W (P.image u)).length≤fLoss :=
      S.guardW _ (visible_neighbors_iff.mp um).1
    have dsum : mass D (fun u => (targetsInto E W (P.image u)).length)≤mass D (fun _ => dLoss) :=
      DegreeLedger.sum_map_le D _ _ dEach
    have fsum : mass F (fun u => (targetsInto E W (P.image u)).length)≤mass F (fun _ => fLoss) :=
      DegreeLedger.sum_map_le F _ _ fEach
    rw [mass_const] at dsum fsum
    have h := Nat.mul_le_mul_left dLoss dl
    have p := Nat.mul_le_mul_left fLoss visible
    rw [Nat.mul_comm fLoss vVis] at p
    change fLoss*F.length≤_ at p
    omega
  have occupied : (centerOccupied P W).length≤done.length+fixed.length := by
    unfold centerOccupied
    have le := List.length_filter_le (fun x => decide (x∈W))
      ((done.map Prod.fst++fixed).map P.image)
    simpa only [List.length_map,List.length_append] using le
  apply donor_choice_bound P x W wBan N.wNodup (fun _ _ _ _ _ ne => Graph.adj_complete.mpr ne) 1
  have h := N.dRoom
  have u := S.dCount
  have f := S.fCount
  omega

omit N in
theorem actual_center_room (R : Room Q W qBan wBan floor oc core gc cLoss dLoss fLoss)
    (S : AtStep (oc:=oc) (core:=core) (gc:=gc) (cLoss:=cLoss)
      (dLoss:=dLoss) (fLoss:=fLoss) (Q:=Q) (W:=W) done fixed P marker x root)
    (xcenter : marker x=true) : floor≤(centerChoices P x Q qBan).length :=
  actual_center_visible_room R.visible S xcenter

omit N in
theorem actual_donor_room (R : Room Q W qBan wBan floor oc core gc cLoss dLoss fLoss)
    (S : AtStep (oc:=oc) (core:=core) (gc:=gc) (cLoss:=cLoss)
      (dLoss:=dLoss) (fLoss:=fLoss) (Q:=Q) (W:=W) done fixed P marker x root) :
    1≤(centerChoices P x W wBan).length :=
  actual_donor_visible_room R.visible S
    (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq S.fCount))

end BHPT.SmallCore.Assisted
