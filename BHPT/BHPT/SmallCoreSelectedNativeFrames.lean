module
public import BHPT.SmallCoreExceptionalSelectedFinish
public import BHPT.SmallCoreLeafFinish

@[expose] public section

/-! Restrict the actual pending original leaves to the already placed
selected sites. An indexed entry is a guest and a distinct true original
tip. No capacity is truncated or recreated from a location alone. -/
namespace BHPT.SmallCore.ExceptionalSelected
open Assisted ExceptionalSpread MultiLeaf DiffuseOwner
variable {m w : Nat} {F : Family m} {H : Graph w}
  (Q : Frames F H) (label : Fin m→Fin w)

structure SelectedSites where
  sites : (i : Fin m)→List (Fin (F i).order)
  distinct : ∀ i,(sites i).Nodup
  live : ∀ i u,u∈sites i→u∈(Q i).live
  address : (i : Fin m)→{x // x∈sites i}→Fin m
  placed : ∀ i u,(Q i).placed.image u.val=label (address i u)

set_option quotPrecheck false
variable {Q label} (S : SelectedSites Q label)
local notation "Bgraph" => (nativeAuxGraph (live:=fun i=>(Q i).live) S.sites S.address)

abbrev SelectedSites.graph := Bgraph

def SelectedSites.tape : NativeTape (G:=Bgraph) (fun i=>(Q i).placed) label :=
  actual_spread_tape (fun i=>(Q i).placed) S.sites label S.address S.distinct S.live S.placed

private theorem pending_exact (i : Fin m) (x : Fin (F i).order) :
    x∈(Q i).pending ↔ x∉(Q i).live :=
  ⟨fun p l=>(Q i).separate x l p,fun l=>((Q i).cover x).resolve_left l⟩

private theorem pending_degree_one (i : Fin m) (x : Fin (F i).order)
    (p : x∈(Q i).pending) : (F i).graph.degree x=1 := by
  let A := (F i).graph
  have a := (Q i).parentEdge x p
  let e := Edge.ofDistinct x ((Q i).parent x) (A.adj_ne a)
  have inside : e∈spokes A x :=
    (mem_spokes _ _ _).mpr ⟨Graph.mem_edge_of_adj _ a,ofDistinct_incident _⟩
  have le : (spokes A x).length≤[e].length := by
    apply List.Nodup.length_le_of_subset (show (spokes A x).Nodup from A.nodup.filter _)
    intro d dm
    have de := same_other_of_spokes A x dm inside
      (((Q i).onlyParent x p (other x d) (spoke_other_neighbor A x dm)).trans
        ((Q i).onlyParent x p (other x e) (spoke_other_neighbor A x inside)).symm)
    exact List.mem_singleton.mpr de
  have pos := A.degree_pos_of_adj a
  change A.degree x≤1 at le
  exact Nat.le_antisymm le (Nat.succ_le_of_lt pos)

private theorem remaining_site_ticket {T : Tree} {L : List (Fin T.order)} {u v : Fin T.order}
    (leaf : v∈withheldLeaves T.graph u) (fresh : v∉L) :
    (u,v)∈siteTickets T L (tipCount T) u := by
  unfold siteTickets
  have size : (freeTips T L u).length≤tipCount T u := List.length_filter_le _ _
  rw [List.take_of_length_le size]
  exact List.mem_map.mpr ⟨v,by simp [freeTips,leaf,fresh],rfl⟩

theorem SelectedSites.row_exact (i : Fin m) (t : Fin (F i).order×Fin (F i).order) :
    t∈auxRows (live:=fun i=>(Q i).live) S.sites i ↔
      t.2∈(Q i).pending ∧ t.1=(Q i).parent t.2 ∧ t.1∈S.sites i := by
  constructor
  · intro h
    have a := ticket_spec h
    have p := (pending_exact (Q:=Q) i t.2).mpr a.2.2
    exact ⟨p,((Q i).onlyParent t.2 p t.1
      ((F i).graph.adj_symm (withheld_degree _ _ _ a.2.1).2)),a.1⟩
  · rintro ⟨p,he,s⟩
    have arc := (Q i).parentEdge t.2 p
    have z : t.2∈withheldLeaves (F i).graph t.1 := by
      apply tip_membership.mpr
      refine ⟨?_,he.symm ▸ (F i).graph.adj_symm arc⟩
      exact pending_degree_one (Q:=Q) i t.2 p
    apply List.mem_flatMap.mpr
    refine ⟨t.1,s,?_⟩
    cases t
    exact remaining_site_ticket z ((pending_exact (Q:=Q) i _).mp p)

def SelectedSites.selectedPending (i : Fin m) :=
  (Q i).pending.filter fun tip => decide ((Q i).parent tip∈S.sites i)

def SelectedSites.pendingTape : List (OriginalAux F) :=
  (List.finRange m).flatMap fun i =>
    (S.selectedPending i).map (fun tip => ⟨i,((Q i).parent tip,tip)⟩)

theorem SelectedSites.pending_tape_exact :
    (auxTape (live:=fun i=>(Q i).live) S.sites).Perm S.pendingTape := by
  have nd : S.pendingTape.Nodup := by
    unfold SelectedSites.pendingTape
    apply List.pairwise_flatMap.mpr
    refine ⟨?_,?_⟩
    · intro i _
      exact List.Pairwise.map _ (fun x y ne eq =>
        ne (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj eq).2))) ((Q i).pendingND.filter _)
    · apply (List.nodup_finRange m).imp
      intro i j ne x xm y ym eq
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp xm
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp ym
      exact ne (congrArg Sigma.fst eq)
  apply (List.perm_ext_iff_of_nodup (aux_distinct S.sites S.distinct) nd).mpr
  intro t
  obtain ⟨i,p,u⟩ := t
  rw [aux_exact,S.row_exact]
  constructor
  · rintro ⟨live,r,ok⟩
    change p=(Q i).parent u at r
    subst p
    exact List.mem_flatMap.mpr
      ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨live,decide_eq_true ok⟩,rfl⟩⟩
  · intro h
    obtain ⟨j,_,p⟩ := List.mem_flatMap.mp h
    obtain ⟨v,vm,eq⟩ := List.mem_map.mp p
    have a : j=i := congrArg Sigma.fst eq
    subst j
    cases eq
    exact ⟨(List.mem_filter.mp vm).1,rfl,of_decide_eq_true (List.mem_filter.mp vm).2⟩

end BHPT.SmallCore.ExceptionalSelected
