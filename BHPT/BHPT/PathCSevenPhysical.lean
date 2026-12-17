module
public import BHPT.PathCSevenSweep

@[expose] public section

namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep CPrecharge
variable {b m j q g n t : Nat} {L : SideLayout b}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {S : Sweep I}
local notation "V" => Fin (hostOrder b)

theorem paid_count (S : Sweep I) (i : Fin m) :
    (S.before.filter (rowSeven i)).length =
      (S.bills.filter (fun p=>rowSeven i (S.labels.owner p.job))).length := by
  have h := (S.jobs.map S.labels.owner).filter (rowSeven i)
  simpa only [Sweep.before,List.filter_map,List.map_map,List.length_map,Function.comp_def]
    using h.length_eq.symm

/-- Count the old pin label exactly through a path already spent at C. -/
theorem goneSeven_occupied (S : Sweep I) {i : Fin m} {x : V}
    (h : x∈goneSeven S i) : S.occupied i x := by
  obtain ⟨a,ha,xs⟩ := List.mem_flatMap.mp h
  obtain ⟨work,w0,rfl⟩ := List.mem_map.mp (List.mem_filter.mp ha).1
  obtain ⟨P,p0,rfl⟩ := List.mem_map.mp (S.jobs.symm.subset w0)
  have row := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp ha).2).1
  have y := (S.labels.row P.job (S.listed p0)).trans row
  refine ⟨P,p0,y,?_⟩
  have l := S.labels.left P.job (S.listed p0)
  have r := S.labels.right P.job (S.listed p0)
  rcases (show x=startAt I (S.labels.owner P.job) ∨ x=stopAt I (S.labels.owner P.job)
    from by simpa only [endsList,List.mem_cons,List.not_mem_nil,or_false] using xs) with e|e
  · exact ⟨0,(P.fixed _ l.1).trans (l.2.trans e.symm)⟩
  · exact ⟨Fin.last P.job.length,(P.fixed _ r.1).trans (r.2.trans e.symm)⟩

private theorem visits_hits {G : Graph (hostOrder b)} (P : List (Work.Bill (G:=G) (g:=m))) (x : V) :
    (P.filter fun p=>decide (x∈sites p.entry)).length ≤
      column (visits (Work.entries P)) x := by
  induction P with
  | nil => exact Nat.le_refl 0
  | cons p P ih =>
    change _ ≤ column (sites p.entry ++ visits (Work.entries P)) x
    unfold column at ih ⊢
    rw [List.countP_append]
    by_cases h : x∈sites p.entry
    · have e : 0 < (sites p.entry).countP (fun y:V=>y==x) :=
        List.countP_pos_iff.mpr ⟨x,h,beq_self_eq_true x⟩
      simp only [List.filter_cons,decide_eq_true h,ite_true,List.length_cons]
      omega
    · simp only [List.filter_cons,decide_eq_false h,Bool.false_eq_true,ite_false]
      omega

theorem goneSeven_column (S : Sweep I) (x : V) :
    ((List.finRange m).filter (fun i=>decide (x∈goneSeven S i))).length ≤
      column (visits (Work.entries S.bills)) x := by
  apply Nat.le_trans (m:=(S.bills.filter (fun p=>decide (x∈sites p.entry))).length)
  · have h := List.Nodup.length_le_of_subset
      ((List.nodup_finRange m).filter (fun i=>decide (x∈goneSeven S i)))
      (l₂:=(S.bills.filter (fun p=>decide (x∈sites p.entry))).map (fun p=>p.job.guest)) (by
        intro i hi
        obtain ⟨p,hp,g,⟨u,ue⟩⟩ :=
          goneSeven_occupied S (of_decide_eq_true (List.mem_filter.mp hi).2)
        have f : x∈sites p.entry :=
          List.mem_map.mpr ⟨u,List.mem_finRange _,ue⟩
        exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,decide_eq_true f⟩,g⟩)
    simpa only [List.length_map] using h
  · exact visits_hits _ x

theorem goneSeven_row (S : Sweep I) (i : Fin m) (h : Nat)
    (paid : (S.bills.filter (fun p=>rowSeven i (S.labels.owner p.job))).length≤h) :
    (goneSeven S i).length≤2*h := by
  rw [goneSeven_length,paid_count]
  exact Nat.mul_le_mul_left _ paid

end BHPT.PathCase.StageG.CPanel
