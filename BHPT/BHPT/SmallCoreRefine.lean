module
public import BHPT.LeafPacking

@[expose] public section

/-! Genuine normalization receipts: an original guest may live inside
a larger merged guest at an arbitrary vertex map. Only the exact
occurrences that survive are used to recover the original packing. -/
namespace BHPT.SmallCore

namespace GuestEmbedding

def comp (f : Edge.Embedding u v) (g : Edge.Embedding v w) :
    Edge.Embedding u w where
  toFun x := g.toFun (f.toFun x)
  injective eq := f.injective (g.injective eq)

theorem map_endpoints (f : Edge.Embedding v w) (e : Edge v) :
    ((Edge.map f e).low = f.toFun e.low ∧ (Edge.map f e).high = f.toFun e.high) ∨
    ((Edge.map f e).low = f.toFun e.high ∧ (Edge.map f e).high = f.toFun e.low) := by
  unfold Edge.map Edge.ofDistinct
  split
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

theorem map_comp (f : Edge.Embedding u v) (g : Edge.Embedding v w) (e : Edge u) :
    Edge.map (comp f g) e = Edge.map g (Edge.map f e) := by
  apply Subtype.ext
  have L : (Edge.map (comp f g) e).val =
      Orientation.name (g.toFun (f.toFun e.low),g.toFun (f.toFun e.high)) :=
    Leaf.name_ofDistinct _
  have R : (Edge.map g (Edge.map f e)).val = Orientation.name
      (g.toFun (Edge.map f e).low, g.toFun (Edge.map f e).high) :=
    Leaf.name_ofDistinct _
  rw [L,R]
  rcases map_endpoints f e with ⟨one,two⟩ | ⟨one,two⟩
  · rw [one,two]
  · rw [one,two]
    exact (Orientation.name_swap (g.toFun (f.toFun e.low),g.toFun (f.toFun e.high))).symm

end GuestEmbedding

variable {m k n : Nat} {F : Family m} {G : Family k}

structure Refinement (F : Family m) (G : Family k) where
  target : Fin m → Fin k
  embed : (i : Fin m) → Edge.Embedding (F i).order (G (target i)).order
  edgeInside : ∀ i e, e ∈ (F i).graph.edges →
    Edge.map (embed i) e ∈ (G (target i)).graph.edges
  separate : ∀ {o p : Leaf.Occurrence F}, o ∈ Leaf.occurrences F → p ∈ Leaf.occurrences F →
    (⟨target o.1,Edge.map (embed o.1) o.2⟩ : Leaf.Occurrence G) =
      ⟨target p.1,Edge.map (embed p.1) p.2⟩ → o=p

def Refinement.occurrence (R : Refinement F G) (o : Leaf.Occurrence F) : Leaf.Occurrence G :=
  ⟨R.target o.1,Edge.map (R.embed o.1) o.2⟩

theorem Refinement.mem_occurrence (R : Refinement F G) {o : Leaf.Occurrence F}
    (ho : o ∈ Leaf.occurrences F) : R.occurrence o ∈ Leaf.occurrences G :=
  Leaf.occurs_iff.mpr (R.edgeInside _ _ (Leaf.occurs_iff.mp ho))

/-- Restrictions of a packing along an actual disjoint guest
refinement pack the original guests; no fresh edge is inserted. -/
def Refinement.restore (R : Refinement F G) (P : Packing n G) : Packing n F := by
  let out (i : Fin m) := GuestEmbedding.comp (R.embed i) (P.embeddings (R.target i))
  let oldEdge (o : Leaf.Occurrence F) := Edge.map (out o.1) o.2
  let newEdge (o : Leaf.Occurrence G) := Edge.map (P.embeddings o.1) o.2
  have ok : (Leaf.occurrences G).map newEdge = paidEdges G P.embeddings :=
    Leaf.map_occurrences P.embeddings
  have oldOk : (Leaf.occurrences F).map oldEdge = paidEdges F out := Leaf.map_occurrences out
  have disjoint : ((Leaf.occurrences G).map newEdge).Nodup := ok.symm ▸ P.disjoint
  have sep {a b : Leaf.Occurrence F} (ha : a∈Leaf.occurrences F)
      (hb : b∈Leaf.occurrences F) (eq : oldEdge a = oldEdge b) : a=b := by
    apply R.separate ha hb
    change R.occurrence a = R.occurrence b
    have images : newEdge (R.occurrence a) = newEdge (R.occurrence b) := by
      unfold oldEdge out at eq
      rw [GuestEmbedding.map_comp,GuestEmbedding.map_comp] at eq
      exact eq
    exact BHPT.Binary.eq_of_nodup_key _ newEdge disjoint
      (R.mem_occurrence ha) (R.mem_occurrence hb) images
  exact ⟨out,oldOk ▸ List.pairwise_map.mpr
    ((Leaf.occurrences_unique F).imp_of_mem (fun ha hb ne obs => ne (sep ha hb obs)))⟩

/-- Normalization may be chained without waiting to build the packed
host. Distinctness is tracked on original edge occurrences. -/
def Refinement.trans {l : Nat} {H : Family l}
    (R : Refinement F G) (S : Refinement G H) : Refinement F H where
  target i := S.target (R.target i)
  embed i := GuestEmbedding.comp (R.embed i) (S.embed (R.target i))
  edgeInside i e he := by
    rw [GuestEmbedding.map_comp]
    exact S.edgeInside _ _ (R.edgeInside i e he)
  separate := by
    intro a b ha hb eq
    apply R.separate ha hb
    apply S.separate (R.mem_occurrence ha) (R.mem_occurrence hb)
    rw [GuestEmbedding.map_comp,GuestEmbedding.map_comp] at eq
    exact eq

end BHPT.SmallCore
