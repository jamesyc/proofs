module
public import BHPT.PathCaseAPinStock
public import BHPT.PathCaseADegreeLocalFloor

@[expose] public section

/-! Count the finite geometry lost before ordinary jobs are sampled:
actual parity leaves and prior edges beyond the original pin census.
The canonical path tips are not another loss: they are already
subtracted in the ordinary P1 coefficient. -/
namespace BHPT.AtomPrep.Parity.Program
open Decomp PathCase Coins Nibble PinMerge Binary SmallCore AtomDecomposition
variable {g K w l c n : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l (hostOrder n))
    {P : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans P) (high : 2≤baseCut w K (hostOrder n))
    (ok : ∀ i,(S.plans i).Allowed (C i))
    {R : (S.trim C high ok).body.Expansion} (B : BulkBoard R (hostOrder n) c)

theorem actual_job_edge_count (I : S.D.Installed (hostOrder n)) (s : NormalStock n F) :
    (hostBudget n:Rat) ≤ (debit C:Rat)+(W.ids.length:Rat)+(S.D.prior.length:Rat)+B.ordinaryEdges := by
  let Q := S.trim C high ok
  let dl := (List.finRange Q.body.jobs.length).flatMap fun a =>
    ((Q.templates I a).graph.edges.map (Q.source I a))
  have subset : exteriorOccurrences C⊆S.D.prior++dl := by
    intro o mem
    have live : Q.Alive o := (exterior_mem C o).mp mem
    rcases Q.covered I live with prior|⟨a,e,hm,rfl⟩
    · exact List.mem_append_left _ (S.D.mem_prior.mpr prior)
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨a,List.mem_finRange _,List.mem_map.mpr ⟨e,hm,rfl⟩⟩)
  have nd : (exteriorOccurrences C).Nodup := (Leaf.occurrences_unique W.family).filter _
  have c := nd.length_le_of_subset subset
  have h := debit_identity C
  rw [List.length_append] at c
  have d : (dl.length:Rat)=B.ordinaryEdges := by
    rw [show dl.length=((List.finRange Q.body.jobs.length).map
      (fun a=>(Q.templates I a).graph.edges.length)).sum from by
        simp only [dl,List.length_flatMap,List.length_map]]
    rw [PinColor.cast_sum_nat,List.map_map]
    unfold BulkBoard.ordinaryEdges
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    have j := ((R.origin a).all_internal).length_eq
    change ((Q.body.job a).2.graph.edges.map (Edge.map (R.origin a).embedding)).length=
      (B.job a).graph.edges.length at j
    erw [List.length_map] at j
    exact congrArg (fun m : Nat=>(m:Rat)) j
  have total := W.budget.trans s.full
  have cut : hostBudget n≤debit C+W.ids.length+S.D.prior.length+dl.length := by omega
  have J := Rat.natCast_le_natCast.mpr cut
  simpa only [Rat.natCast_add,d] using J

theorem actual_volume_debit (I : S.D.Installed (hostOrder n)) (s : NormalStock n F)
    (U : Volume C n) (stock : U.unpinned=hostBudget n-S.D.pinMass)
    (fee : Nat) (prior : S.D.prior.length≤S.D.pinMass+fee) :
    (U.ordinary:Rat)+(tipsDue C:Rat)≤B.ordinaryEdges+((W.ids.length+fee:Nat):Rat) := by
  have h := S.actual_job_edge_count C high ok B I s
  have room := U.room
  have ord : U.ordinary+debit C+tipsDue C=U.unpinned := by
    unfold Volume.ordinary
    omega
  have m : U.unpinned+S.D.pinMass=hostBudget n := by
    have pos := U.remains
    rw [stock] at pos ⊢
    exact Nat.sub_add_cancel (by omega)
  have c := congrArg (fun a : Nat=>(a:Rat)) (congrArg (·+S.D.pinMass) ord |>.trans m)
  simp only [Rat.natCast_add] at c
  have e := Rat.natCast_le_natCast.mpr prior
  simp only [Rat.natCast_add] at e ⊢
  grind

end BHPT.AtomPrep.Parity.Program
