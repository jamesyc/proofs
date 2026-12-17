module
public import BHPT

public section
namespace BHPT.Paper

/-- At equality, an edge-disjoint packing lists each host edge exactly once. -/
theorem decomposes (P : Packing n F) (h : totalEdges F = hostBudget n) :
    (paidEdges F P.embeddings).Perm (Edge.complete (hostOrder n)) :=
  P.decomposes h

end BHPT.Paper
