module
public import BHPT.AtomDecompCrop
public import BHPT.AtomTreeTemplate
public import BHPT.AtomBackupDegree
public import BHPT.AtomResourceFibres
public import BHPT.AtomEdgeRejoin

@[expose] public section

namespace BHPT.AtomPrep

/-- Enumeration over a noduplicate list retains original identities.
No instance of decidable equality is required for the jobs. -/
theorem Decomp.get_inj {α : Type} {L : List α} (d : L.Nodup)
    {i j : Fin L.length} (e : L.get i=L.get j) : i=j := by
  rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
  · exact False.elim (List.pairwise_iff_getElem.mp d i.val j.val i.isLt j.isLt lt e)
  · exact Fin.ext eq
  · exact False.elim (List.pairwise_iff_getElem.mp d j.val i.val j.isLt i.isLt gt e.symm)

namespace OriginalAtom

variable {T : Tree} {K : Nat} (A : OriginalAtom T K)

noncomputable def localGraph : Graph A.free.length := by
  classical
  exact ⟨(Edge.complete _).filter (fun e => decide (T.graph.Adj (A.free.get e.low) (A.free.get e.high))),
    (Edge.complete_nodup _).filter _⟩

theorem local_adj {x y} :
    A.localGraph.Adj x y ↔ T.graph.Adj (A.free.get x) (A.free.get y) := by
  classical
  constructor
  · rintro ⟨e,m,h⟩
    have a := of_decide_eq_true (List.mem_filter.mp m).2
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    exact a
    exact T.graph.adj_symm a
  · intro a
    have ne : x≠y := fun h => Graph.adj_ne a (congrArg _ h)
    obtain ⟨e,m,h⟩ := Graph.adj_complete.mpr ne
    refine ⟨e,List.mem_filter.mpr ⟨m,decide_eq_true ?_⟩,h⟩
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    exact a
    exact T.graph.adj_symm a

theorem push {x L} (w : A.localGraph.walk x L) :
    T.graph.walk (A.free.get x) (L.map A.free.get) := by
  induction L generalizing x with
  | nil => trivial
  | cons y L ih => exact ⟨A.local_adj.mp w.1,ih w.2⟩

def unpack {x y} (p : A.localGraph.Path x y) : T.graph.Path (A.free.get x) (A.free.get y) where
  tail := p.tail.map A.free.get
  isWalk := A.push p.isWalk
  endpoint := by
    rw [←List.map_cons,List.getLast?_map,p.endpoint]
    rfl
  distinct := List.pairwise_map.mpr (p.distinct.imp fun ne h => ne (Decomp.get_inj A.freeDistinct h))

def number (x : Fin T.order) : Fin A.free.length :=
  if h : x∈A.free then ⟨A.free.idxOf x,List.idxOf_lt_length_iff.mpr h⟩ else ⟨0,A.positive⟩

theorem get_number {x} (h : x∈A.free) : A.free.get (A.number x)=x := by
  rw [number,dite_eq_left h]
  exact List.getElem_idxOf _

theorem number_get (x) : A.number (A.free.get x)=x :=
  Decomp.get_inj A.freeDistinct (A.get_number (List.get_mem _ _))

theorem local_acyclic : A.localGraph.acyclic := by
  intro x y p q
  have e : p.tail.map A.free.get = q.tail.map A.free.get :=
    T.acyclic (A.unpack p) (A.unpack q)
  have f : A.number ∘ A.free.get = id := funext A.number_get
  simpa only [List.map_map,f,List.map_id] using congrArg (List.map A.number) e

theorem pull {x L} (hx : x∈A.free) (w : (T.graph.induce A.free).walk x L) :
    A.localGraph.walk (A.number x) (L.map A.number) ∧ (∀ y∈x::L,y∈A.free) := by
  induction L generalizing x with
  | nil => exact ⟨trivial,by simpa⟩
  | cons y L ih =>
    have e := (T.graph.adj_induce _).mp w.1
    obtain ⟨u,v⟩ := ih e.2.2 w.2
    refine ⟨⟨A.local_adj.mpr ?_,u⟩,fun z hz => ?_⟩
    · rw [A.get_number hx,A.get_number e.2.2]
      exact e.1
    · exact (List.mem_cons.mp hz).elim (fun h => h.symm ▸ hx) (v z)

theorem local_connected : A.localGraph.connected := by
  intro x y
  obtain ⟨p⟩ := A.connected _ (A.free.get_mem x) _ (A.free.get_mem y)
  obtain ⟨w,m⟩ := A.pull (A.free.get_mem x) p.isWalk
  rw [A.number_get] at w
  refine ⟨⟨p.tail.map A.number,w,?_,?_⟩⟩
  · have t := congrArg (Option.map A.number) p.endpoint
    rw [←List.getLast?_map,List.map_cons,A.number_get] at t
    simpa only [Option.map_some,A.number_get] using t
  · have t : ((A.free.get x::p.tail).map A.number).Nodup := by
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ p.distinct
      intro a b ha hb ne eq
      apply ne
      exact (A.get_number (m a ha)).symm.trans ((congrArg A.free.get eq).trans (A.get_number (m b hb)))
    simpa only [List.map_cons,A.number_get] using t

noncomputable def tree : Tree :=
  ⟨A.free.length,A.positive,A.localGraph,A.local_connected,A.local_acyclic⟩

end OriginalAtom
end BHPT.AtomPrep
