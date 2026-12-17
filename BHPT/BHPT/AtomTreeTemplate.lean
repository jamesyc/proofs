module
public import BHPT.AtomCandidate
public import BHPT.Rooting

@[expose] public section

namespace BHPT.AtomPrep

variable {v g a : Nat}

def freeLocalEmbedding (k a : Nat) : Edge.Embedding k (k+a) where
  toFun := Fin.castAdd a
  injective {_ _} e := Fin.ext (congrArg (fun z : Fin (k+a) => z.val) e)

def attachmentEdge {k a : Nat} (f : Fin a×Fin k) : Edge (k+a) :=
  ⟨(Fin.castAdd a f.2,Fin.natAdd k f.1),by
    have l := f.2.isLt
    change f.2.val < k+f.1.val
    omega⟩

theorem attachment_edge_inj {k a : Nat} {f h : Fin a×Fin k}
    (e : attachmentEdge f=attachmentEdge h) : f=h := by
  have p := Prod.mk.inj (congrArg Subtype.val e)
  have a := congrArg Fin.val p.2
  have b := congrArg Fin.val p.1
  exact Prod.ext (Fin.ext (Nat.add_left_cancel a)) (Fin.ext b)

theorem attached_high {k a : Nat} (f : Fin a×Fin k) : k≤(attachmentEdge f).high.val := by
  change k≤k+f.1.val
  omega

theorem internal_high {k a : Nat} (e : Edge k) : (Edge.map (freeLocalEmbedding k a) e).high.val<k := by
  unfold Edge.map Edge.ofDistinct
  split <;> first | exact e.high.isLt | exact e.low.isLt

/-- Build the graph underlying a literal atom, from a whole
nonempty tree of free vertices and its at-most-two edges to the
fixed boundary. The resulting rank bound is derived, not assumed. -/
def atomTreeGraph (Q : Tree) (A : List (Fin a×Fin Q.order)) (nd : A.Nodup) :
    Graph (Q.order+a) where
  edges := Q.graph.edges.map (Edge.map (freeLocalEmbedding Q.order a))++A.map attachmentEdge
  nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.pairwise_map.mpr (Q.graph.nodup.imp (fun ne e => ne (Leaf.map_edge_inj _ e))),
      List.pairwise_map.mpr (nd.imp (fun ne e => ne (attachment_edge_inj e))),?_⟩
    intro e he f hf eq
    obtain ⟨E,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hf
    have p := internal_high (a := a) E
    have q := attached_high x
    rw [eq] at p
    omega

def atomTemplateOfTree (guest : Fin g) (Q : Tree) (A : List (Fin a×Fin Q.order))
    (nd : A.Nodup) (small : A.length≤2)
    (inPlace : Fin a→Fin v) (slotOK : Fin v→Bool) (edgeOK : Edge v→Bool) :
    AtomTemplate v g where
  guest := guest
  free := Q.order
  fixed := a
  graph := atomTreeGraph Q A nd
  edgeBound := by
    change (Q.graph.edges.map (Edge.map (freeLocalEmbedding Q.order a))++A.map attachmentEdge).length≤Q.order+1
    simp only [List.length_append,List.length_map]
    have p := Q.order_eq_size_add_one
    unfold Tree.size at p
    omega
  anchor := inPlace
  slotOK := slotOK
  edgeOK := edgeOK

theorem atom_tree_graph_edges (Q : Tree) (A : List (Fin a×Fin Q.order)) (nd : A.Nodup) :
    (atomTreeGraph Q A nd).edges.length+1=Q.order+A.length := by
  change (Q.graph.edges.map (Edge.map (freeLocalEmbedding Q.order a))++A.map attachmentEdge).length+1=_
  simp only [List.length_append,List.length_map]
  have o := Q.order_eq_size_add_one
  unfold Tree.size at o
  omega

end BHPT.AtomPrep
