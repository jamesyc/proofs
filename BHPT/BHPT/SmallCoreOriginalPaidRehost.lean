module
public import BHPT.SmallCoreSpecialSplice
public import BHPT.SmallCoreAssistedLargeStep

@[expose] public section

namespace BHPT.SmallCore.PartialEmbedding

variable {G : Graph v} {H J : Graph w} {live : List (Fin v)}
  (f : PartialEmbedding G H live)

theorem pay_original_pair {u z : Fin v} (um : u∈live) (zm : z∈live) (adj : G.Adj u z) :
    Edge.ofDistinct (f.image u) (f.image z)
      (fun e => G.adj_ne adj (f.injectiveOn um zm e))∈f.payment (fun _ => true) := by
  have ne := G.adj_ne adj
  let e := Edge.ofDistinct u z ne
  have em := G.mem_edge_of_adj ne adj
  have uEither := ofDistinct_incident ne
  have zEither : endpoint e z := by
    rw [←other_ofDistinct ne]
    exact other_is_endpoint _ _
  have ends : e.low∈live ∧ e.high∈live := by
    rcases uEither with a|a <;> rcases zEither with b|b
    · exact False.elim (ne (a.trans b.symm))
    · exact ⟨a ▸ um,b ▸ zm⟩
    · exact ⟨b ▸ zm,a ▸ um⟩
    · exact False.elim (ne (a.trans b.symm))
  let src : OwnedSource G live (fun _ => true) :=
    ⟨e,mem_ownedSource.mpr ⟨em,ends.1,ends.2,rfl⟩⟩
  refine List.mem_map.mpr ⟨src,List.mem_attach _ _,Subtype.ext ?_⟩
  change (Edge.ofDistinct (f.image e.low) (f.image e.high) _).val=_
  rw [Leaf.name_ofDistinct,Leaf.name_ofDistinct]
  rcases uEither with a|a <;> rcases zEither with b|b
  · exact False.elim (ne (a.trans b.symm))
  · rw [←a,←b]
  · rw [←a,←b]
    exact Orientation.name_swap (f.image u,f.image z)
  · exact False.elim (ne (a.trans b.symm))

/-- Change the availability graph by checking the paid ORIGINAL
edges, not every edge of the old host palette. Their literal
identities and the embedding are unchanged. -/
def rehostPaid (avail : f.payment (fun _ => true)⊆J.edges) : PartialEmbedding G J live where
  image := f.image
  injectiveOn := f.injectiveOn
  adjacent := by
    intro x y xm ym h
    let e := Edge.ofDistinct (f.image x) (f.image y) (fun a => G.adj_ne h (f.injectiveOn xm ym a))
    refine ⟨e,avail (f.pay_original_pair xm ym h),?_⟩
    unfold e Edge.ofDistinct
    split
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩

theorem rehost_payment (avail : f.payment (fun _ => true)⊆J.edges) (pick : Edge v→Bool) :
    (f.rehostPaid avail).payment pick=f.payment pick := rfl

end BHPT.SmallCore.PartialEmbedding

namespace BHPT.SmallCore.Assisted.PaidOriginal
open PartialEmbedding
variable {T : Tree} {H : Graph w} {old : List (Fin T.order)}
  {f : PartialEmbedding T.graph H old} {F : DirectedSystem w} {extra : List (Fin T.order)}
  {out : PartialEmbedding T.graph H (old++extra)}
  (P : PaidOriginal f F extra out) (keep : ∀ u∈old,out.image u=f.image u)

private theorem named (e : Edge w) (x y : Fin w) (eq : e.val=Orientation.name (x,y))
    (n : noLoops F) (h : (x,y)∈F) : e∈orientedDebit F n :=
  (Subtype.ext ((Leaf.name_ofDistinct _).trans eq.symm)) ▸ paid_arc n h

include keep in
private theorem original_pair_for_arc (row : Payment T w) (rm : row∈P.rows) :
    T.graph.Adj row.1.1 row.1.2 ∧
      row.1.1∈old++extra ∧ row.1.2∈old++extra ∧
      out.image row.1.1=f.image row.1.1 ∧ out.image row.1.2=row.2 := by
  obtain ⟨origin,tip,notOld⟩ := P.owner row rm
  exact ⟨(withheld_degree _ _ _ tip).2,List.mem_append_left _ origin,
    List.mem_append_right _ (P.extraExact.symm ▸ List.mem_map.mpr ⟨row,rm,rfl⟩),
    keep _ origin,P.host row rm⟩

include P keep in
/-- Exact union of actually paid original old core edges and the
newly grafted original leaf edges. This lets the global EarlyRun
consume a native assisted step without forgetting its witness or
assuming an independent compatible placement. -/
theorem exact_payment (nl : noLoops F) (nd : (orientedDebit F nl).Nodup)
    (fresh : ∀ e∈orientedDebit F nl,e∉f.payment (fun _ => true)) :
    (f.payment (fun _ => true)++orientedDebit F nl).Perm (out.payment (fun _ => true)) := by
  refine (List.perm_ext_iff_of_nodup
    (List.nodup_append.mpr ⟨f.payment_nodup _,nd,fun e em a am eq => fresh a am (eq ▸ em)⟩)
    (out.payment_nodup _)).mpr ?_
  intro e
  have use (x y : Fin T.order) (xm : x∈old++extra) (ym : y∈old++extra)
      (adj : T.graph.Adj x y) (name : e.val=Orientation.name (out.image x,out.image y)) :
      e∈out.payment (fun _ => true) :=
    (Subtype.ext ((Leaf.name_ofDistinct _).trans name.symm)) ▸ out.pay_original_pair xm ym adj
  constructor
  · intro em
    rcases List.mem_append.mp em with core|leaf
    · have eName : Orientation.name (e.low,e.high)=e.val := by
        unfold Orientation.name
        rw [ite_eq_left (show (e.low,e.high).1.val≤(e.low,e.high).2.val from Nat.le_of_lt e.property)]
        rfl
      obtain ⟨x,xm,y,ym,a,b,h⟩ := f.payment_contact (fun _ => true)
        (List.mem_map.mpr ⟨e,core,eName.symm⟩)
      apply use x y (List.mem_append_left _ xm) (List.mem_append_left _ ym) h
      rw [keep _ xm,keep _ ym,a,b]
      exact eName.symm
    · obtain ⟨r,_,rfl⟩ := List.mem_map.mp leaf
      have rm : r.val∈directed f P.rows := P.orientation ▸ r.property
      obtain ⟨t,tm,eq⟩ := List.mem_map.mp rm
      obtain ⟨h,xm,ym,orig,target⟩ := P.original_pair_for_arc keep t tm
      refine use t.1.1 t.1.2 xm ym h ?_
      rw [Leaf.name_ofDistinct,orig,target]
      exact congrArg Orientation.name eq.symm
  · intro em
    have name : Orientation.name (e.low,e.high)=e.val := by
      unfold Orientation.name
      rw [ite_eq_left (show (e.low,e.high).1.val≤(e.low,e.high).2.val from Nat.le_of_lt e.property)]
      rfl
    obtain ⟨x,xm,y,ym,xe,ye,adj⟩ := out.payment_contact (fun _ => true)
      (List.mem_map.mpr ⟨e,em,name.symm⟩)
    by_cases both : x∈old ∧ y∈old
    · apply List.mem_append_left
      have eq : e.val=Orientation.name (f.image x,f.image y) := by
        rw [←keep _ both.1,←keep _ both.2,xe,ye,name]
      exact (Subtype.ext ((Leaf.name_ofDistinct _).trans eq.symm)) ▸ f.pay_original_pair both.1 both.2 adj
    · apply List.mem_append_right
      have leaf (a z : Fin T.order) (am : a∈extra) (h : T.graph.Adj a z)
          (order : e.val=Orientation.name (out.image z,out.image a)) : e∈orientedDebit F nl := by
        rw [P.extraExact] at am
        obtain ⟨row,rm,tip⟩ := List.mem_map.mp am
        obtain ⟨origin,rp,_⟩ := P.owner row rm
        have site := withheld_only_parent T.graph row.1.1 row.1.2 z rp (tip.symm ▸ h)
        rw [site,←tip,keep _ origin,P.host row rm] at order
        apply named e _ _ order nl
        rw [P.orientation]
        exact List.mem_map.mpr ⟨row,rm,rfl⟩
      by_cases xo : x∈old
      · have yextra := (List.mem_append.mp ym).resolve_left (fun yo => both ⟨xo,yo⟩)
        exact leaf y x yextra (T.graph.adj_symm adj) (by rw [xe,ye,name])
      · have xextra := (List.mem_append.mp xm).resolve_left xo
        exact leaf x y xextra adj (by rw [xe,ye]; exact name.symm.trans (Orientation.name_swap (e.low,e.high)).symm)

end BHPT.SmallCore.Assisted.PaidOriginal
