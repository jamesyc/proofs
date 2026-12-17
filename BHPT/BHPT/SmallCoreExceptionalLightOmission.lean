module
public import BHPT.SmallCoreExceptionalLightPairBudget
public import BHPT.SmallCoreExceptionalLightOffer
public import BHPT.SmallCoreAnchor

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.Light
open Assisted DiffuseOwner
private theorem physical_omission_live {T : Tree} {D : List (Edge w)} {L : List (Fin T.order)}
    (P : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) D) L)
    (s root : Fin T.order) (Q W C : List (Fin w))
    (parent : ∀ u∈L,T.graph.Adj s u→
      u∈T.coreLabels ∧ T.graph.depth root u<T.graph.depth root s ∧ P.image u∈W)
    (split : ∀ h∈W,h∉Q) (inQ : C⊆Q) (x : Fin w) (xc : x∈C)
    (missed : x∉(centerChoices P s Q []).filter (fun y=>decide (y∈C))) :
    x∈L.map P.image ∨
      ∃ u∈L,u∈T.coreLabels ∧ T.graph.Adj u s ∧ T.graph.depth root u<T.graph.depth root s ∧
        P.image u∈targetsInto D W x := by
  classical
  by_cases used : x∈L.map P.image
  · exact .inl used
  · have dx : ¬∀ u∈L,T.graph.Adj s u→(debitForest (Edge.graphComplete w) D).Adj x (P.image u) := by
      intro z
      apply missed
      exact List.mem_filter.mpr ⟨mem_forestChoices.mpr
        ⟨mem_maskForest.mpr ⟨inQ xc,by simp⟩,used,z⟩,decide_eq_true xc⟩
    simp only [Classical.not_forall] at dx
    obtain ⟨u,um,edge,contact⟩ := dx
    obtain ⟨core,earlier,donor⟩ := parent u um edge
    have ne : x≠P.image u := fun e=>split _ donor (e ▸ inQ xc)
    exact .inr ⟨u,um,core,T.graph.adj_symm edge,earlier,old_target_into (no_contact_is_paid ne contact) donor⟩


end BHPT.SmallCore.ExceptionalSelected.Light

namespace BHPT.SmallCore.Regular.Layout
open SafePairs Assisted DiffuseOwner ExceptionalSelected ExceptionalSelected.Light
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {T : Tree} {old : List (Fin T.order)} {base : PartialEmbedding T.graph Z.hostGraph old}
variable (date : HeavyOriginalDate T Z.hostGraph old base) (cell : Fin T.order→List (Fin (m+1+p)))
variable {E : List (Edge (m+1+p))} {Q W wBan : List (Fin (m+1+p))}
variable {C : (Z.chronologicalHeavyJob date cell).LightChoice Z E Q W [] wBan} (B : C.Payment)

/-- Every missed original light date at a fixed physical head is
charged either to occupancy in the completed original image or to a
genuine already paid contact at an earlier original donor parent. -/
theorem light_actual_omission
    (oldW : ∀ u∈date.donors,base.image u∈W)
    (split : ∀ y∈W,y∉Q) (incl : ∀ u,cell u⊆Q)
    (e : Tape.Entry (NamedEvent T (m+1+p)) (m+1+p))
    (em : e∈C.rawTape.entries B.original.draws) :
    ∃ s∈date.selected, (∀ a,(e.event a).source=s) ∧
      ∀ x∈cell s,x∉e.keys→
        x∈(Z.chronologicalHeavyJob date cell).fullLive.map B.original.last.frame.image ∨
        ∃ u∈T.coreLabels,T.graph.Adj u s ∧ T.graph.depth date.root u<T.graph.depth date.root s ∧
          B.original.last.frame.image u∈targetsInto (Z.heavyReopenedDebit date E) W x := by
  let J := Z.chronologicalHeavyJob date cell
  have fullND := J.fullCore.nodup_iff.mpr ((List.nodup_finRange _).filter _)
  obtain ⟨K,pre,post,trail,live⟩ := ExceptionalSelected.Light.CoreRun.entered_original_with_trail
    C.walk J.originalSelected J.originalAux Q [] J.cell (333*Q.length/1000) C.exactCells
    C.localStock (List.nodup_append.mp fullND).2.1 B.original.draws B.original.events B.original.last B.original.read e em
  have named : (K.source,true)∈date.todo := by
    change date.todo=pre++(K.source,true)::post at trail
    rw [trail]
    exact List.mem_append_right _ List.mem_cons_self
  have source : K.source∈date.selected := by
    obtain ⟨u,um,eq⟩ := List.mem_map.mp named
    have same : u=K.source := congrArg Prod.fst eq
    exact same ▸ (of_decide_eq_true (congrArg Prod.snd eq) : u∈date.selected)
  have later : date.later=pre.map Prod.fst++K.source::post.map Prod.fst := by
    have h := congrArg (List.map Prod.fst) trail
    change date.todo.map Prod.fst=List.map Prod.fst (pre++(K.source,true)::post) at h
    simpa only [date.todo_names,List.map_append,List.map_cons] using h
  have sLater : K.source∈date.later := date.selectedLater source
  refine ⟨K.source,source,(fun a=>congrArg NamedEvent.source (K.row a)),?_⟩
  intro x atCell miss
  have early (u) (ul : u∈K.live) (adj : T.graph.Adj K.source u) :
      u∈T.coreLabels ∧ T.graph.depth date.root u<T.graph.depth date.root K.source ∧ K.placed.image u∈W := by
    have orig : u∈T.coreLabels := J.fullCore.mem_iff.mp (K.retained ul)
    have live' : K.live=pre.reverse.map Prod.fst++(date.donors++date.aux) := by
      simpa only [J,chronologicalHeavyJob,date.done_names] using live
    have xMem := List.mem_append.mp (live' ▸ ul)
    have compl : B.original.last.frame.image u=K.placed.image u := K.same u ul
    have dle : T.graph.depth date.root u≤T.graph.depth date.root K.source := by
      rcases xMem with up|up
      · have thenBefore : u∈pre.map Prod.fst := by simpa only [List.map_reverse,List.mem_reverse] using up
        have order := date.ordered
        rw [later] at order
        exact (List.pairwise_append.mp order).2.2 _ thenBefore _ List.mem_cons_self
      · rcases List.mem_append.mp up with donor|aux
        · exact date.prior _ donor _ sLater
        · exact False.elim ((date.next_independent _ source).1 _ aux adj)
    have dlt : T.graph.depth date.root u<T.graph.depth date.root K.source :=
      (adjacent_depth_direction T date.root adj).resolve_left (Nat.not_lt_of_ge dle)
    refine ⟨orig,dlt,compl ▸ ?_⟩
    rcases xMem with up|up
    · have inRest : u∈date.todo.map Prod.fst := by
        rw [date.todo_names,later]
        exact List.mem_append_left _ (by simpa only [List.map_reverse,List.mem_reverse] using up)
      rcases (roster_split date.todo u).mp inRest with sampled|donor
      · exact False.elim ((date.next_independent _ source).2 _ (date.sampled_todo.mem_iff.mp sampled) adj)
      · exact (B.donors u donor).1
    · rcases List.mem_append.mp up with donor|aux
      · have oldMember : u∈J.old := by
          change u∈date.done.map Prod.fst++date.aux
          rw [date.done_names]
          exact List.mem_append_left _ donor
        have present := B.original.last.kept u oldMember
        exact present.symm ▸ oldW u donor
      · exact False.elim ((date.next_independent _ source).1 _ aux adj)
  have missing := physical_omission_live K.placed K.source date.root Q W (cell K.source)
    early split (incl _) x atCell (K.menu ▸ miss)
  rcases missing with occupied|⟨u,uOld,h,adj,dep,paid⟩
  · obtain ⟨u,um,hit⟩ := List.mem_map.mp occupied
    exact .inl (List.mem_map.mpr ⟨u,K.retained um,(K.same u um).trans hit⟩)
  · exact .inr ⟨u,h,adj,dep,(K.same u uOld).symm ▸ paid⟩

end BHPT.SmallCore.Regular.Layout
