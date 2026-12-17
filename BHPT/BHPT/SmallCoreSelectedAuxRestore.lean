module
public import BHPT.SmallCoreSelectedNativeInputs
public import BHPT.SmallCoreOriginalLeafFrame

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.AuxSnapshot
open Assisted MultiLeaf
variable {T : Tree} {w : Nat} {H J : Graph w} {old new : List (Fin T.order)}
    {f : PartialEmbedding T.graph H old} (S : AuxSnapshot f)
    (g : PartialEmbedding T.graph J new)
    (extend : old⊆new)
    (coreOnly : new⊆T.coreLabels)
    (same : ∀ u∈old,g.image u=f.image u)
    (absent : ∀ u∈S.tips,S.paidAt.image u∉new.map g.image)

private theorem no_old_tip_core (u : Fin T.order) (h : u∈S.tips) : u∉T.coreLabels := by
  intro co
  obtain ⟨v,_,tip⟩ := S.leaves u h
  have d := (withheld_degree _ _ _ tip).1
  have c := (T.mem_coreLabels u).mp co
  omega

/-- Reattach the exact earlier auxiliary tips to the newly placed
core without changing either embedding on its known domain. -/
def with_core : PartialEmbedding T.graph (Edge.graphComplete w) (new++S.tips) := by
  let image (u : Fin T.order) := if u∈new then g.image u else S.paidAt.image u
  have notNew (u) (h : u∈S.tips) : u∉new := fun x=>S.no_old_tip_core u h (coreOnly x)
  have inCore (u) (h : u∈new) : image u=g.image u := ite_eq_left h
  have inOld (u) (h : u∈S.tips) : image u=S.paidAt.image u := ite_eq_right (notNew u h)
  let inj : ∀ ⦃u v⦄,u∈new++S.tips→v∈new++S.tips→image u=image v→u=v := by
    intro u v um vm e
    rcases List.mem_append.mp um with uc|ut <;> rcases List.mem_append.mp vm with vc|vt
    · exact g.injectiveOn uc vc ((inCore _ uc).symm.trans (e.trans (inCore _ vc)))
    · exact False.elim (absent v vt (List.mem_map.mpr ⟨u,uc,(inCore _ uc).symm.trans (e.trans (inOld _ vt))⟩))
    · exact False.elim (absent u ut (List.mem_map.mpr ⟨v,vc,(inCore _ vc).symm.trans (e.symm.trans (inOld _ ut))⟩))
    · exact S.paidAt.injectiveOn (List.mem_append_right _ ut) (List.mem_append_right _ vt)
        ((inOld _ ut).symm.trans (e.trans (inOld _ vt)))
  exact ⟨image,fun {u v} hu hv e=>@inj u v hu hv e,fun a b edge=>Graph.adj_complete.mpr (fun h=>T.graph.adj_ne edge (inj a b h))⟩

theorem with_core_image (u : Fin T.order) (h : u∈new) :
    (S.with_core g coreOnly absent).image u=g.image u := ite_eq_left h

theorem with_core_tip (u : Fin T.order) (h : u∈S.tips) :
    (S.with_core g coreOnly absent).image u=S.paidAt.image u :=
  ite_eq_right (fun x=>S.no_old_tip_core u h (coreOnly x))

include extend same in
private theorem with_core_old_image (u : Fin T.order) (h : u∈old++S.tips) :
    (S.with_core g coreOnly absent).image u=S.paidAt.image u := by
  rcases List.mem_append.mp h with a|b
  · exact (S.with_core_image g coreOnly absent u (extend a)).trans ((same u a).trans (S.preserved u a).symm)
  · exact S.with_core_tip g coreOnly absent u b

theorem payment_splice (f₀ : PartialEmbedding T.graph H old)
    {full : List (Fin T.order)} (g₀ : PartialEmbedding T.graph J full)
    (keep : ∀ u∈old,g₀.image u=f₀.image u) (sub : old⊆full) :
    (f₀.payment (fun _=>true)++g₀.payment (PartialEmbedding.resumeOwner old)).Perm
      (g₀.payment (fun _=>true)) := by
  have copy (e : Edge T.order) (hm : e∈PartialEmbedding.ownedSource T.graph old (fun _=>true))
      (nm : e∈PartialEmbedding.ownedSource T.graph full (fun _=>true)) :
      f₀.transport (owner:=fun _=>true) ⟨e,hm⟩=g₀.transport (owner:=fun _=>true) ⟨e,nm⟩ := by
    have c := PartialEmbedding.mem_ownedSource.mp hm
    unfold PartialEmbedding.transport
    simp only [keep e.low c.2.1,keep e.high c.2.2.1]
  have convert {s : PartialEmbedding.OwnedSource T.graph old (fun _=>true)} :
      f₀.transport s∈g₀.payment (fun _=>true) := by
    have h := PartialEmbedding.mem_ownedSource.mp s.property
    have u : s.val∈PartialEmbedding.ownedSource T.graph full (fun _=>true) :=
      PartialEmbedding.mem_ownedSource.mpr ⟨h.1,sub h.2.1,sub h.2.2.1,rfl⟩
    exact List.mem_map.mpr ⟨⟨s.val,u⟩,List.mem_attach _ _,(copy s.val _ _).symm⟩
  have other {s : PartialEmbedding.OwnedSource T.graph full (PartialEmbedding.resumeOwner old)} :
      g₀.transport s∈g₀.payment (fun _=>true) := by
    have h := PartialEmbedding.mem_ownedSource.mp s.property
    exact List.mem_map.mpr ⟨⟨s.val,PartialEmbedding.mem_ownedSource.mpr ⟨h.1,h.2.1,h.2.2.1,rfl⟩⟩,
      List.mem_attach _ _,rfl⟩
  have nd : (f₀.payment (fun _=>true)++g₀.payment (PartialEmbedding.resumeOwner old)).Nodup := by
    refine List.nodup_append.mpr ⟨f₀.payment_nodup _,g₀.payment_nodup _,?_⟩
    intro a am b bm eq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp am
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp bm
    have h := PartialEmbedding.mem_ownedSource.mp u.property
    have k := PartialEmbedding.mem_ownedSource.mp v.property
    have vFull : v.val∈PartialEmbedding.ownedSource T.graph full (fun _=>true) :=
      PartialEmbedding.mem_ownedSource.mpr ⟨k.1,k.2.1,k.2.2.1,rfl⟩
    have uFull : u.val∈PartialEmbedding.ownedSource T.graph full (fun _=>true) :=
      PartialEmbedding.mem_ownedSource.mpr ⟨h.1,sub h.2.1,sub h.2.2.1,rfl⟩
    have hPhys : g₀.transport (owner:=fun _=>true) ⟨u.val,uFull⟩=
        g₀.transport (owner:=fun _=>true) ⟨v.val,vFull⟩ := (copy u.val _ _).symm.trans eq
    have uv := congrArg Subtype.val (g₀.transport_injective hPhys)
    have off : ¬(v.val.low∈old ∧ v.val.high∈old) := by
      simpa only [PartialEmbedding.resumeOwner,Bool.not_eq_true',decide_eq_false_iff_not] using k.2.2.2
    exact off ⟨uv ▸ h.2.1,uv ▸ h.2.2.1⟩
  apply (List.perm_ext_iff_of_nodup nd (g₀.payment_nodup _)).mpr
  intro edge
  constructor
  · intro em
    rcases List.mem_append.mp em with a|b
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp a
      exact convert
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp b
      exact other
  · intro em
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp em
    have e := PartialEmbedding.mem_ownedSource.mp u.property
    by_cases inOld : u.val.low∈old∧u.val.high∈old
    · have h : u.val∈PartialEmbedding.ownedSource T.graph old (fun _=>true) :=
        PartialEmbedding.mem_ownedSource.mpr ⟨e.1,inOld.1,inOld.2,rfl⟩
      exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨_,h⟩,List.mem_attach _ _,copy u.val _ _⟩)
    · have h : u.val∈PartialEmbedding.ownedSource T.graph full (PartialEmbedding.resumeOwner old) :=
        PartialEmbedding.mem_ownedSource.mpr ⟨e.1,e.2.1,e.2.2.1,by simp [PartialEmbedding.resumeOwner,inOld]⟩
      exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨_,h⟩,List.mem_attach _ _,rfl⟩)

include extend same in
theorem with_core_suffix_payment :
    ((S.with_core g coreOnly absent).payment (PartialEmbedding.resumeOwner new)).Perm S.bill := by
  let assembled := S.with_core g coreOnly absent
  refine (List.perm_ext_iff_of_nodup (assembled.payment_nodup _) (S.paidAt.payment_nodup _)).mpr ?_ |>.trans S.billExact
  intro edge
  have owner (e : Edge T.order) (adj : e∈T.graph.edges) (l : e.low∈new++S.tips) (h : e.high∈new++S.tips)
      (notBoth : ¬(e.low∈new ∧ e.high∈new)) :
      e.low∈old++S.tips ∧ e.high∈old++S.tips ∧ ¬(e.low∈old ∧ e.high∈old) := by
    have a : T.graph.Adj e.low e.high := ⟨e,adj,.inl ⟨rfl,rfl⟩⟩
    by_cases lo : e.low∈new
    · have tip := (List.mem_append.mp h).resolve_left (fun hi=>notBoth ⟨lo,hi⟩)
      obtain ⟨u,oldU,fan⟩ := S.leaves _ tip
      have n := withheld_only_parent _ _ _ _ fan (T.graph.adj_symm a)
      exact ⟨List.mem_append_left _ (n.symm ▸ oldU),List.mem_append_right _ tip,fun z=>notBoth ⟨extend z.1,extend z.2⟩⟩
    · have tip := (List.mem_append.mp l).resolve_left lo
      obtain ⟨u,oldU,fan⟩ := S.leaves _ tip
      have n := withheld_only_parent _ _ _ _ fan a
      exact ⟨List.mem_append_right _ tip,List.mem_append_left _ (n.symm ▸ oldU),fun z=>notBoth ⟨extend z.1,extend z.2⟩⟩
  have copy (e : Edge T.order)
      (i : e∈PartialEmbedding.ownedSource T.graph (new++S.tips) (PartialEmbedding.resumeOwner new))
      (j : e∈PartialEmbedding.ownedSource T.graph (old++S.tips) (PartialEmbedding.resumeOwner old)) :
      assembled.transport ⟨e,i⟩=S.paidAt.transport ⟨e,j⟩ := by
    have p := PartialEmbedding.mem_ownedSource.mp j
    unfold PartialEmbedding.transport assembled
    simp only [S.with_core_old_image g extend coreOnly same absent _ p.2.1,
      S.with_core_old_image g extend coreOnly same absent _ p.2.2.1]
  constructor
  · intro em
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp em
    have e := PartialEmbedding.mem_ownedSource.mp u.property
    have p := owner _ e.1 e.2.1 e.2.2.1 (by simpa only [PartialEmbedding.resumeOwner,Bool.not_eq_true',decide_eq_false_iff_not] using e.2.2.2)
    have j : u.val∈PartialEmbedding.ownedSource T.graph (old++S.tips) (PartialEmbedding.resumeOwner old) :=
      PartialEmbedding.mem_ownedSource.mpr ⟨e.1,p.1,p.2.1,by simp [PartialEmbedding.resumeOwner,p.2.2]⟩
    exact List.mem_map.mpr ⟨⟨_,j⟩,List.mem_attach _ _,(copy u.val _ _).symm⟩
  · intro em
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp em
    have e := PartialEmbedding.mem_ownedSource.mp u.property
    have sub : old++S.tips⊆new++S.tips := fun _ h=>(List.mem_append.mp h).elim
      (fun h=>List.mem_append_left _ (extend h)) (List.mem_append_right _)
    have oldBoth : ¬(u.val.low∈old ∧ u.val.high∈old) := by simpa only [PartialEmbedding.resumeOwner,Bool.not_eq_true',decide_eq_false_iff_not] using e.2.2.2
    have newBoth : ¬(u.val.low∈new ∧ u.val.high∈new) := by
      intro both
      exact oldBoth ⟨(List.mem_append.mp e.2.1).resolve_right (fun h=>S.no_old_tip_core _ h (coreOnly both.1)),
        (List.mem_append.mp e.2.2.1).resolve_right (fun h=>S.no_old_tip_core _ h (coreOnly both.2))⟩
    have j : u.val∈PartialEmbedding.ownedSource T.graph (new++S.tips) (PartialEmbedding.resumeOwner new) :=
      PartialEmbedding.mem_ownedSource.mpr ⟨e.1,sub e.2.1,sub e.2.2.1,by simp [PartialEmbedding.resumeOwner,newBoth]⟩
    exact List.mem_map.mpr ⟨⟨_,j⟩,List.mem_attach _ _,copy u.val _ _⟩

include extend same in
theorem with_core_whole_payment :
    (g.payment (fun _=>true)++S.bill).Perm ((S.with_core g coreOnly absent).payment (fun _=>true)) :=
  ((S.with_core_suffix_payment g extend coreOnly same absent).symm.append_left _).trans
    (payment_splice g _ (S.with_core_image g coreOnly absent) (fun _ h=>List.mem_append_left _ h))

end BHPT.SmallCore.ExceptionalSelected.AuxSnapshot
