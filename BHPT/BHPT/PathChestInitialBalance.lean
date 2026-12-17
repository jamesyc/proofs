module
public import BHPT.PathChestSideCharges

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore

variable {v g t h f l m : Nat} {J : FProgram v g t} {G : Graph v}
  {side : Fin v → Bool} {P3 : List (Fin v × Fin v)}

theorem initial_sides (s : Fin v → Bool) (z : Bool)
    (cross : ∀ a∈P3,s a.1≠s a.2)
    (stock : G.edges.length = 3*P3.length + 11*t)
    (diags : ∀ e, edgeDiag s G.edges e + longDiag J s e = (P3.length:Int)+3*t) :
    sideSum s (initialRow J G s P3) z = 0 := by
  rw [show initialRow J G s P3 = FDiscrepancy s G P3 (requestsOf J) from
    funext (initialRow_eq J G s P3)]
  unfold FDiscrepancy
  rw [side_add,side_sub,side_physical,side_short s z _ cross,side_long]
  have u := diags z
  have w := diags (!z)
  omega

theorem no_support {o : Fin v} (s : Fin v → Bool)
    (physical : ∀ e∈G.edges,e.low≠o ∧ e.high≠o)
    (pairs : ∀ e∈P3,e.1≠o ∧ e.2≠o)
    (jobs : ∀ i, (J.ends i).1≠o ∧ (J.ends i).2≠o) :
    initialRow J G s P3 o = 0 := by
  have a : signedStock s o G.edges = 0 := by
    unfold signedStock
    have z (e : Edge v) (h : e∈G.edges) : signedEndpoints s o e.low e.high = 0 := by
      simp [signedEndpoints,(physical e h).1.symm,(physical e h).2.symm]
    rw [List.map_congr_left z]
    exact empty_total _
  have p : endIncidence o P3 = 0 := by
    unfold endIncidence
    have z (e : Fin v × Fin v) (h : e∈P3) : point o e.1 + point o e.2 = 0 := by
      simp [point,(pairs e h).1.symm,(pairs e h).2.symm]
    rw [List.map_congr_left z]
    rw [DegreeLedger.sum_map_const,Nat.zero_mul]
  have g : signedJobs s o (requestsOf J) = 0 := by
    unfold signedJobs
    have z (e : Fin v × Fin v) (h : e∈requestsOf J) : signedEndpoints s o e.1 e.2 = 0 := by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      simp [signedEndpoints,(jobs i).1.symm,(jobs i).2.symm]
    rw [List.map_congr_left z]
    exact empty_total _
  rw [initialRow_eq,FDiscrepancy,a,p,g]
  rfl

end BHPT.PathCase.StageG
