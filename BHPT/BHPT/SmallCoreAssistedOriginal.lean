module
public import BHPT.SmallCoreAssistedGood

@[expose] public section

namespace BHPT.SmallCore.Assisted

def freeTips (T : Tree) (old : List (Fin T.order)) (u : Fin T.order) : List (Fin T.order) :=
  (withheldLeaves T.graph u).filter (fun v => !decide (v∈old))

def siteTickets (T : Tree) (old : List (Fin T.order)) (cap : Fin T.order→Nat)
    (u : Fin T.order) : List (Fin T.order×Fin T.order) :=
  ((freeTips T old u).take (cap u)).map (fun v => (u,v))

def ticketRoster (T : Tree) (old : List (Fin T.order)) (cap : Fin T.order→Nat)
    (centers : List (Fin T.order)) : List (Fin T.order×Fin T.order) :=
  centers.flatMap (siteTickets T old cap)

theorem site_ticket_spec {T : Tree} {old : List (Fin T.order)} {cap} {u : Fin T.order}
    {t : Fin T.order×Fin T.order} (m : t∈siteTickets T old cap u) :
    t.1=u ∧ t.2∈withheldLeaves T.graph u ∧ t.2∉old := by
  obtain ⟨v,vm,rfl⟩ := List.mem_map.mp m
  have vm := List.mem_of_mem_take vm
  have vinfo := List.mem_filter.mp vm
  refine ⟨rfl,vinfo.1,?_⟩
  have e := vinfo.2
  change (!decide (v∈old))=true at e
  simpa using e

theorem ticket_spec {T : Tree} {old : List (Fin T.order)} {cap} {centers : List (Fin T.order)}
    {t : Fin T.order×Fin T.order} (m : t∈ticketRoster T old cap centers) :
    t.1∈centers ∧ t.2∈withheldLeaves T.graph t.1 ∧ t.2∉old := by
  obtain ⟨u,um,tm⟩ := List.mem_flatMap.mp m
  have info := site_ticket_spec tm
  exact ⟨info.1.symm ▸ um,info.1.symm ▸ info.2.1,info.2.2⟩

theorem original_tip_injective {T : Tree} {A B : Fin T.order×Fin T.order}
    (a : A.2∈withheldLeaves T.graph A.1) (b : B.2∈withheldLeaves T.graph B.1) (eq : A.2=B.2) :
    A=B := by
  have e := T.graph.adj_symm (withheld_degree _ _ _ b).2
  have root := withheld_only_parent T.graph A.1 A.2 B.1 a (eq.symm ▸ e)
  exact Prod.ext root.symm eq

theorem tickets_nodup (T : Tree) (old : List (Fin T.order)) (cap : Fin T.order→Nat)
    {centers : List (Fin T.order)} (nd : centers.Nodup) : (ticketRoster T old cap centers).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro u _
    have dn : ((freeTips T old u).take (cap u)).Nodup :=
      ((withheld_distinct T.graph u).filter _).take
    exact List.Pairwise.map _ (fun a b no e => no (congrArg Prod.snd e)) dn
  · apply nd.imp
    intro u v ne a am b bm eq
    have left : a.1=u := (site_ticket_spec am).1
    have right : b.1=v := (site_ticket_spec bm).1
    exact ne (left.symm.trans ((congrArg Prod.fst eq).trans right))

theorem tickets_at_site (T : Tree) (old : List (Fin T.order)) (cap : Fin T.order→Nat)
    {centers : List (Fin T.order)} (nd : centers.Nodup) (u : Fin T.order) :
    ((ticketRoster T old cap centers).filter (fun t => decide (t.1=u))).length≤cap u := by
  let L := (ticketRoster T old cap centers).filter (fun t => decide (t.1=u))
  have sub : L⊆siteTickets T old cap u := by
    intro t tm
    obtain ⟨src,its,mem⟩ := List.mem_flatMap.mp (List.mem_filter.mp tm).1
    have hr : t.1=u := of_decide_eq_true (List.mem_filter.mp tm).2
    have us := (site_ticket_spec mem).1.symm.trans hr
    exact us ▸ mem
  have h := (show L.Nodup from (tickets_nodup T old cap nd).filter _).length_le_of_subset sub
  change L.length≤cap u
  unfold siteTickets at h
  rw [List.length_map,List.length_take] at h
  omega

theorem site_ticket_count (T : Tree) (old : List (Fin T.order)) {cap} (u : Fin T.order)
    (haveStock : cap u≤(freeTips T old u).length) :
    (siteTickets T old cap u).length=cap u := by
  simp [siteTickets,Nat.min_eq_left haveStock]

open Classical in
/-- Withholding leaf vertices turns paper pile capacity into actual
original tickets. The successful common-probe capacities can be
computed as sums over sites or measured on this exact same bank. -/
theorem common_site_sum {T : Tree} {old : List (Fin T.order)} {cap}
    {centers : List (Fin T.order)} (s : Test (Fin w)) (ok : Fin T.order→Fin w→Prop)
    (supply : ∀ u∈centers,cap u≤(freeTips T old u).length) :
    (common (ticketRoster T old cap centers) (fun t x => ok t.1 x) s).length =
      mass centers (fun u => if (∀ y∈s.heads,ok u y) then cap u else 0) := by
  classical
  unfold common ticketRoster mass
  rw [List.filter_flatMap,List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u um
  change (List.filter (fun t : Fin T.order×Fin T.order => @decide (∀ y∈s.heads,ok t.1 y) (List.decidableBAll (ok t.1) s.heads))
    (siteTickets T old cap u)).length = if (∀ y∈s.heads,ok u y) then cap u else 0
  by_cases h : ∀ y∈s.heads,ok u y
  · have eq : (siteTickets T old cap u).filter
        (fun t => @decide (∀ y∈s.heads,ok t.1 y) (List.decidableBAll (ok t.1) s.heads))=siteTickets T old cap u := by
      apply List.filter_eq_self.mpr
      intro t hm
      exact @decide_eq_true _ (List.decidableBAll (ok t.1) s.heads) ((site_ticket_spec hm).1.symm ▸ h)
    rw [eq,ite_eq_left h]
    exact site_ticket_count T old u (supply u um)
  · have eq : (siteTickets T old cap u).filter
        (fun t => @decide (∀ y∈s.heads,ok t.1 y) (List.decidableBAll (ok t.1) s.heads))=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro t ht
      obtain ⟨m,cond⟩ := List.mem_filter.mp ht
      have scond : ∀ y∈s.heads,ok t.1 y := @of_decide_eq_true _ (List.decidableBAll (ok t.1) s.heads) cond
      exact h ((site_ticket_spec m).1 ▸ scond)
    rw [eq,ite_eq_right h]
    rfl

end BHPT.SmallCore.Assisted
