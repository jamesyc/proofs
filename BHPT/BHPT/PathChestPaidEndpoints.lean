module
public import BHPT.PathChestPaidParity

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep

variable {v g n : Nat} {H : Graph v}


def rosterPairs (D : PieceRoster H g n) : List (Fin v × Fin v) :=
  (List.finRange n).map fun i => ((D.job i).start,(D.job i).stop)

theorem roster_parity (D : PieceRoster H g n) (P : PaidOrdinaryAtoms D.templates)
    (x : Fin v) :
    edgeIncidence x (P.choices.flatMap AtomChoice.edges)%2 =
      endIncidence x (rosterPairs D)%2 := by
  let tips := fun i => ((D.job i).start,(D.job i).stop)
  have h := ends_permute x (P.allJobs.map tips)
  rw [List.map_map] at h
  refine Eq.trans ?_ (congrArg (· % 2) h)
  apply flat_debit
  intro i _
  obtain ⟨a,R⟩ := i
  have u := run_parity ((D.job a).run R) x
  rw [Piece.run_edges,Piece.run_start,Piece.run_finish] at u
  exact u

theorem get_list {ι : Type} (A : List ι) : (List.finRange A.length).map A.get=A := by
  rw [List.finRange,List.map_ofFn]
  exact List.ofFn_getElem

end BHPT.PathCase.StageG
