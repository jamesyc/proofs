module
public import BHPT.AtomTupleCounting
public import BHPT.BinaryWitnessTests
public import BHPT.LeafEdges

@[expose] public section

namespace BHPT.AtomPrep

open Binary Nibble PinMerge
variable {v g j : Nat}

/-- The paid resource universe for the ordinary atom problem: one
token per demanded component, actual undirected host edges, and
one guest-slot token per free image. Anchors do not use new slots. -/
abbrev AtomResourceCount (j v g : Nat) := j+(Edge.complete v).length+g*v

def jobToken (a : Fin j) : Fin (AtomResourceCount j v g) :=
  ⟨a.val,by have h := a.isLt; unfold AtomResourceCount; omega⟩

def physicalToken (j : Nat) (e : Edge v) : Fin (AtomResourceCount j v g) :=
  let z := indexIn (Edge.complete v) e (Edge.mem_complete e)
  ⟨j+z.val,by have h := z.isLt; unfold AtomResourceCount; omega⟩

def freeSlotToken (j : Nat) (i : Fin g) (x : Fin v) : Fin (AtomResourceCount j v g) :=
  let z := pairCode i x
  ⟨j+(Edge.complete v).length+z.val,by have h := z.isLt; unfold AtomResourceCount; omega⟩

theorem job_token_inj {a b : Fin j} (e : jobToken (v := v) (g := g) a=jobToken b) : a=b :=
  Fin.ext (congrArg (fun a : Fin (AtomResourceCount j v g) => a.val) e)

theorem physical_token_inj {e f : Edge v}
    (h : physicalToken (g := g) j e=physicalToken j f) : e=f := by
  apply index_injective (hx := Edge.mem_complete e) (hy := Edge.mem_complete f)
  apply Fin.ext
  have v := congrArg Fin.val h
  change j+(indexIn _ e _).val=j+(indexIn _ f _).val at v
  exact Nat.add_left_cancel v

theorem free_slot_token_inj {i i' : Fin g} {x x' : Fin v}
    (h : freeSlotToken j i x=freeSlotToken j i' x') : i=i' ∧ x=x' := by
  have p := congrArg Fin.val h
  change j+(Edge.complete v).length+(pairCode i x).val=
    j+(Edge.complete v).length+(pairCode i' x').val at p
  exact pairCode_inj (Fin.ext (Nat.add_left_cancel p))

theorem job_physical_distinct (a : Fin j) (e : Edge v) :
    jobToken (g := g) a≠physicalToken j e := by
  intro h
  have x := congrArg Fin.val h
  change a.val=j+(indexIn _ e _).val at x
  have q := a.isLt
  omega

theorem job_slot_distinct (a : Fin j) (i : Fin g) (x : Fin v) :
    jobToken a≠freeSlotToken j i x := by
  intro h
  have p := congrArg Fin.val h
  change a.val=j+(Edge.complete v).length+(pairCode i x).val at p
  have q := a.isLt
  omega

theorem physical_slot_distinct (e : Edge v) (i : Fin g) (x : Fin v) :
    physicalToken j e≠freeSlotToken j i x := by
  intro h
  have q := congrArg Fin.val h
  let a := indexIn _ e (Edge.mem_complete e)
  change j+a.val=j+(Edge.complete v).length+(pairCode i x).val at q
  have b := a.isLt
  omega

/-- A concrete atom as a graph on free labels and its already
placed boundary. The edge count is the real order bound from a
tree component plus at most two attachment edges. Eligibility
tests are frozen from the current physical and slot ledgers. -/
structure AtomTemplate (v g : Nat) where
  guest : Fin g
  free : Nat
  fixed : Nat
  graph : Graph (free+fixed)
  edgeBound : graph.edges.length≤free+1
  anchor : Fin fixed→Fin v
  slotOK : Fin v→Bool
  edgeOK : Edge v→Bool

structure AtomRealization (S : AtomTemplate v g) where
  embedding : Edge.Embedding (S.free+S.fixed) v
  attends : ∀ i : Fin S.fixed,embedding.toFun (Fin.natAdd S.free i)=S.anchor i
  slotsAllowed : ∀ x : Fin S.free,S.slotOK (embedding.toFun (Fin.castAdd S.fixed x))=true
  edgesAllowed : ∀ e∈S.graph.edges,S.edgeOK (Edge.map embedding e)=true

def AtomRealization.slots {S : AtomTemplate v g} (R : AtomRealization S) : List (Fin v) :=
  (List.finRange S.free).map (fun x => R.embedding.toFun (Fin.castAdd S.fixed x))

def AtomRealization.edges {S : AtomTemplate v g} (R : AtomRealization S) : List (Edge v) :=
  S.graph.edges.map (Edge.map R.embedding)

theorem AtomRealization.slots_distinct {S : AtomTemplate v g} (R : AtomRealization S) : R.slots.Nodup := by
  apply List.pairwise_map.mpr ((List.nodup_finRange _).imp ?_)
  intro x y h eq
  exact h (Fin.ext (congrArg (fun a : Fin (S.free+S.fixed) => a.val) (R.embedding.injective eq)))

theorem AtomRealization.edges_distinct {S : AtomTemplate v g} (R : AtomRealization S) : R.edges.Nodup :=
  List.pairwise_map.mpr (S.graph.nodup.imp (fun h eq => h (Leaf.map_edge_inj R.embedding eq)))

def AtomRealization.footprint {S : AtomTemplate v g} (R : AtomRealization S) (a : Fin j) :
    List (Fin (AtomResourceCount j v g)) :=
  jobToken a::(R.edges.map (physicalToken j)++R.slots.map (freeSlotToken j S.guest))

theorem AtomRealization.footprint_distinct {S : AtomTemplate v g} (R : AtomRealization S) (a : Fin j) :
    (R.footprint a).Nodup := by
  unfold AtomRealization.footprint
  refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨?_,?_,?_⟩⟩
  · intro h
    rcases List.mem_append.mp h with l|r
    · obtain ⟨e,_,x⟩ := List.mem_map.mp l
      exact job_physical_distinct _ _ x.symm
    · obtain ⟨z,_,x⟩ := List.mem_map.mp r
      exact job_slot_distinct _ _ _ x.symm
  · exact List.pairwise_map.mpr (R.edges_distinct.imp (fun h e => h (physical_token_inj e)))
  · exact List.pairwise_map.mpr (R.slots_distinct.imp (fun h e => h (free_slot_token_inj e).2))
  · intro e he z hz eq
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    exact physical_slot_distinct _ _ _ eq

theorem AtomRealization.footprint_rank {S : AtomTemplate v g} (R : AtomRealization S) (a : Fin j) :
    (R.footprint a).length≤2*S.free+2 := by
  simp only [AtomRealization.footprint,AtomRealization.slots,AtomRealization.edges,List.length_cons,
    List.length_append,List.length_map,List.length_finRange]
  have e := S.edgeBound
  omega

theorem AtomRealization.edge_in_footprint {S : AtomTemplate v g} (R : AtomRealization S)
    (a : Fin j) {e : Edge v} (he : e∈R.edges) : physicalToken j e∈R.footprint a :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨e,he,rfl⟩))

theorem AtomRealization.slot_in_footprint {S : AtomTemplate v g} (R : AtomRealization S)
    (a : Fin j) {z : Fin v} (hz : z∈R.slots) : freeSlotToken j S.guest z∈R.footprint a :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨z,hz,rfl⟩))

abbrev AtomChoice {j v g : Nat} (S : Fin j→AtomTemplate v g) :=
  Sigma (fun a => AtomRealization (S a))

def atomChoiceHypergraph {S : Fin j→AtomTemplate v g} (T : List (AtomChoice S)) :
    Hypergraph (AtomResourceCount j v g) T.length where
  support i := (T[i.val]).2.footprint (T[i.val]).1
  vertexNodup i := (T[i.val]).2.footprint_distinct (T[i.val]).1
  present i := by intro h; cases h

end BHPT.AtomPrep
