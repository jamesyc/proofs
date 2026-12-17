module
public import BHPT.SmallCoreRoleRows

@[expose] public section

/-! The role view is an exact partition of the real per-block
large-kind incidences, not a different multigraph or a degree model. -/
namespace BHPT.SmallCore.SafePairs.Shares

open Pairs
variable {l p : Nat} (S : Shares l p)

abbrev RoleIndex := Fin (1001+1001)
def leftIndex (j : Fin 1001) : RoleIndex := j.castAdd 1001
def rightIndex (j : Fin 1001) : RoleIndex := j.natAdd 1001

theorem leftIndex_eq {j k : Fin 1001} : leftIndex j=leftIndex k ↔ j=k := by
  constructor
  · intro eq
    apply Fin.ext
    have a := congrArg (fun x : RoleIndex => x.val) eq
    exact a
  · exact congrArg leftIndex

theorem rightIndex_eq {j k : Fin 1001} : rightIndex j=rightIndex k ↔ j=k := by
  constructor
  · intro eq
    apply Fin.ext
    have z := congrArg Fin.val eq
    change 1001+j.val=1001+k.val at z
    omega
  · exact congrArg rightIndex

theorem differentIndex (j k : Fin 1001) : leftIndex j≠rightIndex k := by
  intro eq
  have z := congrArg Fin.val eq
  change j.val=1001+k.val at z
  have h := j.isLt
  omega

def incIndex : Fin (p+p)→RoleIndex :=
  Fin.addCases
    (fun e => if S.lowSmaller e then leftIndex (S.lowBucket e) else rightIndex (S.lowBucket e))
    (fun e => if S.lowSmaller e then rightIndex (S.highBucket e) else leftIndex (S.highBucket e))

def largeRow (x : Fin l) := (S.row x).filter fun a => !S.isSmall a

def roleRow (x : Fin l) (i : RoleIndex) := bucket (S.largeRow x) S.incIndex i

theorem smaller_original (e : Fin p) :
    S.pairs.incidence.left (S.smallerInc e)=e := by
  unfold smallerInc
  split <;> simp only [lowInc,highInc,lowerInc,upperInc,Pairs.incidence,Fin.addCases_left,
    Fin.addCases_right,id_eq]

theorem larger_original (e : Fin p) :
    S.pairs.incidence.left (S.largerInc e)=e := by
  unfold largerInc
  split <;> simp only [lowInc,highInc,lowerInc,upperInc,Pairs.incidence,Fin.addCases_left,
    Fin.addCases_right,id_eq]

theorem smaller_block (e : Fin p) :
    S.pairs.incidence.right (S.smallerInc e)=S.scheme.leftBlock e := by
  unfold smallerInc scheme
  split <;> simp_all only [lowInc,highInc,lowerInc,upperInc,Pairs.incidence,Fin.addCases_left,
    Fin.addCases_right,ite_true,Bool.false_eq_true,ite_false]

theorem larger_block (e : Fin p) :
    S.pairs.incidence.right (S.largerInc e)=S.scheme.rightBlock e := by
  unfold largerInc scheme
  split <;> simp_all only [lowInc,highInc,lowerInc,upperInc,Pairs.incidence,Fin.addCases_left,
    Fin.addCases_right,ite_true,Bool.false_eq_true,ite_false]

theorem smaller_index (e : Fin p) :
    S.incIndex (S.smallerInc e)=leftIndex (S.scheme.leftBucket e) := by
  unfold smallerInc scheme incIndex
  split <;> simp_all only [lowInc,highInc,lowerInc,upperInc,Fin.addCases_left,
    Fin.addCases_right,ite_true,Bool.false_eq_true,ite_false]

theorem larger_index (e : Fin p) :
    S.incIndex (S.largerInc e)=rightIndex (S.scheme.rightBucket e) := by
  unfold largerInc scheme incIndex
  split <;> simp_all only [lowInc,highInc,lowerInc,upperInc,Fin.addCases_left,
    Fin.addCases_right,ite_true,Bool.false_eq_true,ite_false]

theorem rowRole_left_mem (x : Fin l) (j : Fin 1001) (e : Fin p) :
    S.smallerInc e∈S.roleRow x (leftIndex j) ↔ e∈S.leftRoleRow x j := by
  simp only [roleRow,largeRow,row,leftRoleRow,mem_bucket,List.mem_filter,List.mem_finRange,
    true_and,isSmall,smaller_original,smaller_block,smaller_index,leftIndex_eq]
  rw [S.scheme.graph_left_role]
  change (_ ∧ (!S.small e)=true) ∧ _ ↔ (!S.small e)=true ∧ _
  grind

theorem rowRole_right_mem (x : Fin l) (j : Fin 1001) (e : Fin p) :
    S.largerInc e∈S.roleRow x (rightIndex j) ↔ e∈S.rightRoleRow x j := by
  simp only [roleRow,largeRow,row,rightRoleRow,mem_bucket,List.mem_filter,List.mem_finRange,
    true_and,isSmall,larger_original,larger_block,larger_index,rightIndex_eq]
  rw [S.scheme.graph_right_role]
  change (_ ∧ (!S.small e)=true) ∧ _ ↔ (!S.small e)=true ∧ _
  grind

theorem left_index_shape (a : Fin (p+p)) (j : Fin 1001) (h : S.incIndex a=leftIndex j) :
    a=S.smallerInc (S.pairs.incidence.left a) := by
  revert h
  refine Fin.addCases ?_ ?_ a
  · intro e h
    cases d : S.lowSmaller e
    · simp only [incIndex,Fin.addCases_left,d,Bool.false_eq_true,ite_false] at h
      exact False.elim (differentIndex j _ h.symm)
    · simp only [smallerInc,d,ite_true,Pairs.incidence,Fin.addCases_left,id_eq,lowInc,lowerInc]
  · intro e h
    cases d : S.lowSmaller e
    · simp only [smallerInc,d,Bool.false_eq_true,ite_false,Pairs.incidence,Fin.addCases_right,
        id_eq,highInc,upperInc]
    · simp only [incIndex,Fin.addCases_right,d,ite_true] at h
      exact False.elim (differentIndex j _ h.symm)

theorem right_index_shape (a : Fin (p+p)) (j : Fin 1001) (h : S.incIndex a=rightIndex j) :
    a=S.largerInc (S.pairs.incidence.left a) := by
  revert h
  refine Fin.addCases ?_ ?_ a
  · intro e h
    cases d : S.lowSmaller e
    · simp only [largerInc,d,Bool.false_eq_true,ite_false,Pairs.incidence,Fin.addCases_left,
        id_eq,lowInc,lowerInc]
    · simp only [incIndex,Fin.addCases_left,d,ite_true] at h
      exact False.elim (differentIndex _ j h)
  · intro e h
    cases d : S.lowSmaller e
    · simp only [incIndex,Fin.addCases_right,d,Bool.false_eq_true,ite_false] at h
      exact False.elim (differentIndex _ j h)
    · simp only [largerInc,d,ite_true,Pairs.incidence,Fin.addCases_right,id_eq,highInc,upperInc]

theorem left_role_perm (x : Fin l) (j : Fin 1001) :
    (S.roleRow x (leftIndex j)).Perm ((S.leftRoleRow x j).map S.smallerInc) := by
  have nd : (S.roleRow x (leftIndex j)).Nodup := (((List.nodup_finRange _).filter _).filter _).filter _
  have md : ((S.leftRoleRow x j).map S.smallerInc).Nodup := by
    apply List.pairwise_map.mpr
    apply ((List.nodup_finRange p).filter _).imp
    intro a b ne eq
    exact ne (by simpa only [S.smaller_original] using congrArg S.pairs.incidence.left eq)
  apply (List.perm_ext_iff_of_nodup nd md).mpr
  intro a
  constructor
  · intro has
    have shape := S.left_index_shape a j ((mem_bucket ..).mp has).2
    refine List.mem_map.mpr ⟨S.pairs.incidence.left a,?_,shape.symm⟩
    exact (S.rowRole_left_mem x j _).mp (shape ▸ has)
  · intro has
    obtain ⟨e,h,rfl⟩ := List.mem_map.mp has
    exact (S.rowRole_left_mem x j e).mpr h

theorem right_role_perm (x : Fin l) (j : Fin 1001) :
    (S.roleRow x (rightIndex j)).Perm ((S.rightRoleRow x j).map S.largerInc) := by
  have nd : (S.roleRow x (rightIndex j)).Nodup := (((List.nodup_finRange _).filter _).filter _).filter _
  have md : ((S.rightRoleRow x j).map S.largerInc).Nodup := by
    apply List.pairwise_map.mpr
    apply ((List.nodup_finRange p).filter _).imp
    intro a b ne eq
    exact ne (by simpa only [S.larger_original] using congrArg S.pairs.incidence.left eq)
  apply (List.perm_ext_iff_of_nodup nd md).mpr
  intro a
  constructor
  · intro has
    have shape := S.right_index_shape a j ((mem_bucket ..).mp has).2
    refine List.mem_map.mpr ⟨S.pairs.incidence.left a,?_,shape.symm⟩
    exact (S.rowRole_right_mem x j _).mp (shape ▸ has)
  · intro has
    obtain ⟨e,h,rfl⟩ := List.mem_map.mp has
    exact (S.rowRole_right_mem x j e).mpr h

end BHPT.SmallCore.SafePairs.Shares
