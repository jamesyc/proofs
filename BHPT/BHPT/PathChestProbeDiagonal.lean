module
public import BHPT.PathChestProbeSides

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine BHPT.AtomPrep Wire

variable {b j m n d : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {A : List (Fin j × Fin b)} {M : Fin j → List (Fin (hostOrder b))}
  {S : Fin n→AtomTemplate (hostOrder b) m}
  {owner : Fin j → Option (Fin m)} {V : List (Literal b j)}


theorem edge_concat {v : Nat} (s : Fin v→Bool) (z : Bool)
    (A B : List (Edge v)) :
    edgeDiag s (A++B) z=edgeDiag s A z+edgeDiag s B z := by
  simp only [edgeDiag,List.map_append,List.sum_append]

theorem edge_stock (live : Live L G)
    (s : Fin (hostOrder b)→Bool)
    (sl : ∀ i,s (L.left.toFun i)=false) (sr : ∀ i,s (L.right.toFun i)=true) (z : Bool) :
    edgeDiag s G.edges z=(sideStock L G z:Int) := by
  have p := L.actual_partition G live.active
  have pr {A B : List (Edge (hostOrder b))} (t : A.Perm B) :
      edgeDiag s A z=edgeDiag s B z :=
    count_permutation _ _ t (fun e => EFlip.diagonal z (s e.low) (s e.high))
  rw [←pr p]
  rw [edge_concat,edge_concat,same_charge _ _ _ _ sl,same_charge _ _ _ _ sr,
    cross_charge _ _ sl sr]
  cases z
  · simp [sideStock,FStock.embed]
  · simp [sideStock,FStock.embed]

theorem all_stock (live : Live L G) :
    sideStock L G false + sideStock L G true + crossStock L G=G.edges.length := by
  have p := (L.actual_partition G live.active).length_eq
  simp only [List.length_append,List.length_map] at p
  exact p

end BHPT.PathCase.StageG
