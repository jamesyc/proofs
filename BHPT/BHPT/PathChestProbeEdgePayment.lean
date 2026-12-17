module
public import BHPT.PathChestProbeFlags

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.Coins BHPT.AtomPrep BHPT.Binary BHPT.Nibble NativeSplit WeightedSplit

variable {v g j K c d : Nat} {S : Fin j → AtomTemplate v g}
  {T : List (AtomChoice S)} {w : Fin T.length → Rat}
  {D μ τ h e E ε : Rat} {ω : BulkSite v g j → Bool}

variable {ι : Type}

namespace Wire
variable {Y : List ι} {Z : List (Wire v g j ι)}

open BHPT.SmallCore


theorem canonical {x y : Fin v} {G : Graph v} (p : x≠y) :
    G.Adj x y ↔ Edge.ofDistinct x y p∈G.edges :=
  ⟨fun h => Graph.mem_edge_of_adj p h,fun m => ⟨_,m,ends p rfl⟩⟩

theorem paid_spoke {y : ι → Fin v} {inj : ∀ {i k},y i=y k → i=k}
    (P : List (AtomChoice S)) (G : Graph v) (x : Fin v) (i : ι) :
    AdjBit (GraphRemainder G (P.flatMap AtomChoice.edges)) x (y i) =
      (AdjBit G x (y i) && alive P i (spoke g j x y inj)) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,adjBit_true,adjBit_true]
  by_cases p : x≠y i
  · rw [canonical p,canonical p]
    have e : alive P i (spoke g j x y inj)=true ↔
        Edge.ofDistinct x (y i) p∉P.flatMap AtomChoice.edges := by
      simpa [alive,spoke,line,p] using true_edge P (Edge.ofDistinct x (y i) p)
    rw [e]
    exact Hall.mem_without
  · exact iff_of_false (fun q => p (Graph.adj_ne q))
      (fun q => p (Graph.adj_ne q.1))

theorem asymmetric {y z : ι → Fin v} {x u : Fin v} {i : ι}
    (ne : x≠u) (nt : x≠z i ∨ u≠y i) :
    ∀ t,line g j x (y i)=some t → line g j u (z i)≠some t := by
  intro t h k
  have := two_lines h k
  grind only

end Wire


end BHPT.PathCase.StageG
