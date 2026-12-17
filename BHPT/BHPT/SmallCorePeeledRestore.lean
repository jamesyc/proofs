module
public import BHPT.SmallCorePeeledDonorCore
public import BHPT.SmallCoreAssistedPeelNative
public import BHPT.SmallCoreOriginalLeafFrame
public import BHPT.SmallCoreAssistedReplayStock

@[expose] public section

namespace BHPT.SmallCore.Assisted.PeelStar
open MultiLeaf DiffuseOwner
variable {w : Nat} {T : Tree} {x : Fin w} {heads : List (Fin w)} (S : PeelStar T x heads)
variable {H : Graph w}
    (f : PartialEmbedding T.graph H (peelCoreList T S.root))
    (rooted : f.image S.root=x)

private noncomputable def assigned : List (Payment T w) :=
  S.tips.map fun u => ((S.root,u),S.embed.image u)

private theorem assigned_exact (t : Payment T w) (hm : t∈S.assigned) :
    t.1.1=S.root ∧ t.1.2∈S.tips ∧ t.2=S.embed.image t.1.2 := by
  obtain ⟨u,h,rfl⟩ := List.mem_map.mp hm
  exact ⟨rfl,h,rfl⟩

private theorem perm_of_subset_same_length [DecidableEq α] (L R : List α)
    (nd : L.Nodup) (sub : L⊆R) (n : L.length=R.length) : L.Perm R := by
  induction L generalizing R with
  | nil =>
    have q : R=[] := List.length_eq_zero_iff.mp n.symm
    simp [q]
  | cons x xs ih =>
    have xm : x∈R := sub List.mem_cons_self
    have rest := List.perm_cons_erase xm
    have cut : xs.length=(R.erase x).length := by
      have count := rest.length_eq
      simp only [List.length_cons] at count n
      omega
    have sub' : xs⊆R.erase x := fun u h => (List.mem_erase_of_ne
      (fun eq => (List.nodup_cons.mp nd).1 (by simpa only [←eq] using h))).mpr (sub (List.mem_cons_of_mem _ h))
    exact ((ih _ (List.nodup_cons.mp nd).2 sub' cut).cons x).trans rest.symm

private theorem same_edge {e f : Edge w} {a b : Fin w}
    (ae : endpoint e a) (be : endpoint e b) (af : endpoint f a) (bf : endpoint f b) (ne : a≠b) : e=f := by
  have es := other_recovers a e ae
  have fs := other_recovers a f af
  have et : b=other a e := ((endpoint_left_or_other ae).mp be).resolve_left ne.symm
  have ft : b=other a f := ((endpoint_left_or_other af).mp bf).resolve_left ne.symm
  exact (Subtype.ext ((congrArg Subtype.val es).symm.trans
    ((Leaf.name_ofDistinct _).trans ((congrArg (fun u => Orientation.name (a,u)) (et.symm.trans ft)).trans
      ((Leaf.name_ofDistinct _).symm.trans (congrArg Subtype.val fs))))))

private theorem leaf_not_core {u : Fin T.order} (hu : u∈S.tips) :
    u∉peelCoreList T S.root := by
  have h := S.original hu
  have d := (withheld_degree _ _ _ h).1
  have adj := (withheld_degree _ _ _ h).2
  intro cmp
  rcases List.mem_append.mp cmp with near|root
  · have core : u∈T.coreLabels := List.erase_subset ((orderedForest_perm T S.root _).mem_iff.mp near)
    have ge := (T.mem_coreLabels _).mp core
    omega
  · rw [List.mem_singleton.mp root] at adj
    exact T.graph.adj_irrefl _ adj

include rooted in
/-- Reattach the same early peeled leaf names after planting the
same core root. The true old star invoice is literally reused. -/
theorem restore_peeled (headND : heads.Nodup) (apart : x∉heads)
    (free : ∀ u∈peelCoreList T S.root,f.image u∉heads) :
    ∃ Q : Frame T (Edge.graphComplete w),
      (∀ u∈peelCoreList T S.root,Q.placed.image u=f.image u) ∧
      (∀ u∈S.tips,Q.placed.image u=S.embed.image u) ∧
      (∀ u,u∈Q.live↔u∈peelCoreList T S.root ∨ u∈S.tips) ∧
      (f.payment (fun _ => true)++S.paid).Perm (Q.placed.payment (fun _ => true)) := by
  let full := Edge.graphComplete w
  let g := f.overComplete
  let rows := S.assigned
  have own (t : Payment T w) (hm : t∈rows) := S.assigned_exact t hm
  have rootMem : S.root∈peelCoreList T S.root := List.mem_append_right _ List.mem_cons_self
  have chosenHeads : rows.map Prod.snd=heads := by
    unfold rows assigned
    rw [List.map_map]
    exact S.assignment
  have names : rows.map (fun t => t.1.2)=S.tips := by
    unfold rows assigned
    simp [List.map_map,Function.comp_def]
  have nd : (rows.map (fun t => t.1.2)).Nodup := names.symm ▸ S.tipsNodup
  have hnd : (rows.map Prod.snd).Nodup := chosenHeads.symm ▸ headND
  have legal (t : Payment T w) (hm : t∈rows) : legalSpoke (A:=full) g t := by
    obtain ⟨r,u,h⟩ := own t hm
    have head : t.2∈heads := chosenHeads ▸ List.mem_map.mpr ⟨t,hm,rfl⟩
    have foc : t.1.1∈peelCoreList T S.root := r.symm ▸ rootMem
    refine ⟨foc,r.symm ▸ S.original u,S.leaf_not_core u,?_,?_⟩
    · intro old
      obtain ⟨v,vm,eq⟩ := List.mem_map.mp old
      exact free v vm (eq ▸ head)
    · apply Graph.adj_complete.mpr
      change f.image t.1.1≠t.2
      rw [r,rooted]
      exact fun eq => apart (eq.symm ▸ head)
  obtain ⟨out,keep,arrives,tape⟩ := realize (A:=full) g rows legal nd hnd (fun _ h => h)
  let physically := rows.attach.map (fun t => paidEdge g ⟨t.val,legal t.val t.property⟩)
  have physND : physically.Nodup := tape.1
  let dir := directed g rows
  let nl : noLoops dir := directed_noLoops g rows legal
  have dirList : (orientedDebit dir nl).length=physically.length := by
    simp [dir,orientedDebit,physically,directed]
  have align : (orientedDebit dir nl).Perm physically :=
    (perm_of_subset_same_length physically _ physND
      (fun _ h => actual_directed_name g rows legal h) dirList.symm).symm
  let P : PaidOriginal g dir (rows.map (fun a => a.1.2)) out :=
    ⟨rows,rfl,rfl,nd,fun t h => ⟨(legal t h).1,(legal t h).2.1,(legal t h).2.2.1⟩,arrives⟩
  have bills : physically.Perm S.paid := by
    apply (List.perm_ext_iff_of_nodup physND S.distinct).mpr
    intro e
    constructor
    · intro em
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp em
      have ends := paid_endpoints g ⟨t.val,legal t.val t.property⟩
      have ⟨r,_,_⟩ := own t.val t.property
      have endpointX : endpoint (paidEdge g ⟨t.val,legal t.val t.property⟩) x := by
        have h := ends.1
        change endpoint _ (f.image t.val.1.1) at h
        rwa [r,rooted] at h
      have head : t.val.2∈heads := chosenHeads ▸ List.mem_map.mpr ⟨_,t.property,rfl⟩
      obtain ⟨u,um,ex,ey⟩ := S.paidHead _ head
      exact (same_edge endpointX ends.2 ex ey (fun eq => apart (eq.symm ▸ head))) ▸ um
    · intro em
      obtain ⟨ex,y,yh,ey⟩ := S.atOwner e em
      obtain ⟨t,tm,eq⟩ := List.mem_map.mp (chosenHeads.symm ▸ yh)
      let a : {t // t∈rows} := ⟨t,tm⟩
      let z := paidEdge g ⟨t,legal t tm⟩
      have here : z∈physically := List.mem_map.mpr ⟨a,List.mem_attach _ _,rfl⟩
      have ends := paid_endpoints g ⟨t,legal t tm⟩
      have r := (own t tm).1
      have ax : endpoint z x := by
        have h := ends.1
        change endpoint _ (f.image t.1.1) at h
        rwa [r,rooted] at h
      exact (same_edge ax (eq ▸ ends.2) ex ey (fun eq => apart (eq.symm ▸ yh))) ▸ here
  have disjoint (e) (h : e∈orientedDebit dir nl) : e∉g.payment (fun _ => true) := by
    intro core
    have old := bills.mem_iff.mp (align.mem_iff.mp h)
    obtain ⟨_,y,yh,ey⟩ := S.atOwner e old
    obtain ⟨ed,_,rfl⟩ := List.mem_map.mp core
    have p := PartialEmbedding.mem_ownedSource.mp ed.property
    have l := free _ p.2.1
    have z := free _ p.2.2.1
    have geom := g.transport_ends ed
    change y=(g.transport ed).low ∨ y=(g.transport ed).high at ey
    rcases geom with ⟨a,b⟩|⟨a,b⟩ <;> rcases ey with h|h
    · exact l ((h.trans a) ▸ yh)
    · exact z ((h.trans b) ▸ yh)
    · exact z ((h.trans b) ▸ yh)
    · exact l ((h.trans a) ▸ yh)
  let Q := Frame.from_anchor out S.root (List.mem_append_left _ rootMem)
    (fun u hu => List.mem_append_left _ (peel_core_covers T S.root hu))
  refine ⟨Q,keep,?_,?_,?_⟩
  · intro u um
    exact arrives _ (List.mem_map.mpr ⟨u,um,rfl⟩)
  · intro u
    change u∈peelCoreList T S.root++rows.map (fun r => r.1.2)↔_
    rw [names,List.mem_append]
  · exact ((align.trans bills).symm.append_left (f.payment (fun _ => true))).trans
      (P.exact_payment keep nl (align.nodup_iff.mpr physND) disjoint)

end BHPT.SmallCore.Assisted.PeelStar
