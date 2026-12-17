module
public import BHPT.SmallCoreAssistedBadPairs

@[expose] public section

namespace BHPT.SmallCore.Assisted

/-- Exact physical tail count is bounded by the original effective
capacity. It includes both the guard/mandatory seed and the later
good-test payments, so an old seed ticket cannot be counted twice. -/
theorem directed_cap {T : Tree} {H A : Graph w} {old : List (Fin T.order)}
    (P : PartialEmbedding T.graph H old) (R : List (Payment T w)) (cap : Fin T.order→Nat)
    (perSite : ∀ r∈R,r.1∈siteTickets T old cap r.1.1)
    (due : (R.map Prod.fst).Nodup) (legal : ∀ r∈R,legalSpoke (A:=A) P r)
    (budget : ∀ u,cap u≤q/1000) (x : Fin w) :
    outDegree (directed P R) x≤q/1000 := by
  let L := R.filter (fun t => decide (P.image t.1.1=x))
  have H : outDegree (directed P R) x=L.length := by
    unfold outDegree usage directed
    rw [List.filter_map,List.length_map]
    rfl
  rw [H]
  by_cases n : L=[]
  · simp [n]
  · obtain ⟨r,rm⟩ := List.exists_mem_of_ne_nil L n
    have ht := List.mem_filter.mp rm
    have own : P.image r.1.1=x := of_decide_eq_true ht.2
    have sub : L.map Prod.fst⊆siteTickets T old cap r.1.1 := by
      intro t tm
      obtain ⟨s,sm,re⟩ := List.mem_map.mp tm
      have f := List.mem_filter.mp sm
      have sAt : P.image s.1.1=x := of_decide_eq_true f.2
      have eq := P.injectiveOn (legal s f.1).1 (legal r ht.1).1 (sAt.trans own.symm)
      exact re ▸ (eq ▸ perSite s f.1)
    have nd : (L.map Prod.fst).Nodup := by
      let filterKey (u : Fin T.order×Fin T.order) := decide (P.image u.1=x)
      change (List.map Prod.fst (R.filter (filterKey∘Prod.fst))).Nodup
      rw [←List.filter_map]
      -- Exact filtering itself may use the image of the original first site.
      exact due.filter _
    have t := nd.length_le_of_subset sub
    rw [List.length_map] at t
    have site := budget r.1.1
    unfold siteTickets at t
    rw [List.length_map,List.length_take] at t
    omega

theorem directed_noLoops {T : Tree} {H A : Graph w} {old : List (Fin T.order)}
    (P : PartialEmbedding T.graph H old) (R : List (Payment T w))
    (legal : ∀ r∈R,legalSpoke (A:=A) P r) : noLoops (directed P R) := by
  intro a am
  obtain ⟨r,rm,rfl⟩ := List.mem_map.mp am
  exact A.adj_ne (legal r rm).2.2.2.2

theorem actual_directed_name {T : Tree} {H A : Graph w} {old : List (Fin T.order)}
    (P : PartialEmbedding T.graph H old) (R : List (Payment T w))
    (legal : ∀ r∈R,legalSpoke (A:=A) P r)
    {e : Edge w} (pay : e∈R.attach.map (fun r => paidEdge P ⟨r.val,legal r.val r.property⟩)) :
    e∈orientedDebit (directed P R) (directed_noLoops P R legal) := by
  obtain ⟨r,rm,re⟩ := List.mem_map.mp pay
  let a := (P.image r.val.1.1,r.val.2)
  have m : a∈directed P R := List.mem_map.mpr ⟨r.val,r.property,rfl⟩
  exact List.mem_map.mpr ⟨⟨a,m⟩,List.mem_attach _ _,re⟩

theorem directed_actual_name {T : Tree} {H A : Graph w} {old : List (Fin T.order)}
    (P : PartialEmbedding T.graph H old) (R : List (Payment T w))
    (legal : ∀ r∈R,legalSpoke (A:=A) P r)
    {e : Edge w} (pay : e∈orientedDebit (directed P R) (directed_noLoops P R legal)) :
    e∈R.attach.map (fun r => paidEdge P ⟨r.val,legal r.val r.property⟩) := by
  obtain ⟨a,am,ae⟩ := List.mem_map.mp pay
  obtain ⟨r,rm,rr⟩ := List.mem_map.mp a.property
  refine List.mem_map.mpr ⟨⟨r,rm⟩,List.mem_attach _ _,?_⟩
  apply Subtype.ext
  have eq := congrArg Subtype.val ae
  have k : (paidEdge P (A:=A) ⟨r,legal r rm⟩).val=
      Orientation.name (P.image r.1.1,r.2) := Leaf.name_ofDistinct _
  change (paidEdge P (A:=A) ⟨r,legal r rm⟩).val=e.val
  rw [k]
  change Orientation.name ((P.image r.1.1,r.2) : Fin w×Fin w)=e.val
  rw [rr]
  exact (Leaf.name_ofDistinct _).symm.trans eq

end BHPT.SmallCore.Assisted
