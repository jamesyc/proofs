module
public import BHPT.PathCasePieceSchedule
public import BHPT.PathCasePaidPieces
public import BHPT.OriginalStock
public import BHPT.AtomBulkFinishPairs

@[expose] public section

/-! The unthinned fractional path table. Each genuine original atom
has exactly the uniform distribution on its complete legal placements.
All job-row and point charges are read from that same finite table. -/

namespace BHPT.PathCase.PieceRoster
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary

variable {v g j : Nat} {G : Graph v} (D : PieceRoster G g j)
variable (positive : ∀ a,0<D.free a)

noncomputable def table : List (AtomChoice D.templates) :=
  (List.finRange j).flatMap fun a =>
    ((D.job a).actualCandidates (positive a)).map fun R => (⟨a,R⟩ : AtomChoice D.templates)

noncomputable def tableSize (a : Fin j) : Nat :=
  ((D.job a).actualCandidates (positive a)).length

theorem table_nodup : (D.table positive).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,(List.nodup_finRange j).imp ?_⟩
  · intro a _
    apply List.pairwise_map.mpr
    exact ((D.job a).actualCandidates_nodup (positive a)).imp (fun u eq =>
      u (eq_of_heq ((Sigma.mk.inj (β:=fun a => AtomRealization (D.templates a)) eq).2)))
  · intro a b neq x px y py eq
    obtain ⟨X,_,rfl⟩ := List.mem_map.mp px
    obtain ⟨Y,_,rfl⟩ := List.mem_map.mp py
    exact neq (congrArg Sigma.fst eq)

theorem table_legal (A : AtomChoice D.templates) (ha : A∈D.table positive) :
    D.positionLegal A := by
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp ha
  obtain ⟨R,r,rfl⟩ := List.mem_map.mp h
  exact (D.job a).all_candidates_legal _ _ r

private theorem get_finRange {α : Type} (L : List α) :
    (List.finRange L.length).map L.get=L := by
  apply List.ext_getElem (by simp)
  intro i a b
  simp [List.getElem_finRange]

theorem job_size (a : Fin j) :
    (jobCandidateIDs (D.table positive) a).length=D.tableSize positive a := by
  let T := D.table positive
  have E : (jobCandidateIDs T a).length=(T.filter fun A => decide (a=A.1)).length := by
    unfold jobCandidateIDs
    let K := (List.finRange T.length).filter fun f => decide (a=(T.get f).1)
    change K.length= _
    have h : K.map T.get=T.filter (fun A => decide (a=A.1)) := by
      unfold K
      simpa only [List.filter_map,Function.comp_def] using congrArg
        (List.filter (fun A : AtomChoice D.templates => decide (a=A.1))) (get_finRange T)
    rw [←h,List.length_map]
  rw [E]
  unfold T table
  rw [List.filter_flatMap]
  have h (i : Fin j) (hi : i∈List.finRange j) :
      (((D.job i).actualCandidates (positive i)).map (fun R => (⟨i,R⟩ : AtomChoice D.templates))).filter
          (fun A => decide (a=A.1)) =
      if a=i then ((D.job i).actualCandidates (positive i)).map fun R => (⟨i,R⟩ : AtomChoice D.templates)
      else [] := by
    by_cases e : a=i
    · subst i
      rw [ite_eq_left rfl]
      apply List.filter_eq_self.mpr
      intro R hr
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
      simp
    · simp [List.filter_map,Function.comp_def,e]
  rw [List.length_flatMap]
  have E' : (((List.finRange j).map fun i =>
        ((((D.job i).actualCandidates (positive i)).map (fun R => (⟨i,R⟩ : AtomChoice D.templates))).filter
          fun A => decide (a=A.1)).length).sum) =
    (((List.finRange j).map fun i => if a=i then D.tableSize positive i else 0).sum) := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    rw [h i hi]
    split <;> simp [tableSize]
  rw [E']
  have p : ((List.finRange j).filter fun i => decide (a=i)).Perm [a] :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr (by
      intro i
      simp [eq_comm])
  have e := DegreeLedger.sum_filter_as_weight (List.finRange j) (fun i => decide (a=i))
    (D.tableSize positive)
  rw [show (List.finRange j).filter (fun i => decide (a=i))=[a] from List.perm_singleton.mp p] at e
  simpa only [List.map_singleton,List.sum_singleton,decide_eq_true_eq] using e.symm

noncomputable def uniformWeight (f : Fin (D.table positive).length) : Rat :=
  (D.tableSize positive ((D.table positive).get f).1:Rat)⁻¹

theorem uniform_nonnegative (room : ∀ a,0<D.tableSize positive a)
    (f : Fin (D.table positive).length) : 0≤D.uniformWeight positive f :=
  Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (room _)))

theorem uniform_mass (room : ∀ a,0<D.tableSize positive a) (a : Fin j) :
    atomRawMass (D.table positive) a (D.uniformWeight positive)=1 := by
  unfold atomRawMass
  have eq (f : Fin (D.table positive).length) (m : f∈jobCandidateIDs (D.table positive) a) :
      D.uniformWeight positive f=(D.tableSize positive a:Rat)⁻¹ := by
    unfold uniformWeight
    have h := of_decide_eq_true (List.mem_filter.mp m).2
    change a=((D.table positive).get f).1 at h
    rw [←h]
  rw [List.map_congr_left eq,rat_sum_const,D.job_size]
  exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (room a)))

theorem uniformPoints (K : Nat) (X : Rat) (v0 : 0<v) (X0 : 0≤X)
    (rank : ∀ a,D.free a≤K) (room : ∀ a,0<D.tableSize positive a)
    (floor : ∀ a,((v^D.free a:Nat):Rat)≤X*(D.tableSize positive a:Rat)) :
    BulkPoints (D.table positive) (D.uniformWeight positive) K X 1 := by
  refine ⟨v0,X0,by decide,D.table_nodup positive,D.uniform_nonnegative positive room,
    fun a => by rw [D.uniform_mass positive room]; exact Rat.le_refl,rank,?_⟩
  intro a f hf
  have eq : a=((D.table positive).get f).1 := of_decide_eq_true (List.mem_filter.mp hf).2
  change ((v^D.free a:Nat):Rat)*(D.tableSize positive ((D.table positive).get f).1:Rat)⁻¹≤X
  rw [←eq]
  have pos := Rat.natCast_pos.mpr (room a)
  have h := Rat.mul_le_mul_of_nonneg_right (floor a) (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  rwa [Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt pos),Rat.mul_one] at h

end BHPT.PathCase.PieceRoster
