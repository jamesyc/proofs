module
public import BHPT.SmallCorePairRowSums

@[expose] public section

/-! A single deterministic choice provides the weighted second-side
row bound for every block, on the same actual original pairs. -/
namespace BHPT.SmallCore.SafePairs.Shares.Choice

variable {l p : Nat} {S : Shares l p} (C : S.Choice)

def second (a : Fin (p+p)) : Bool := !C.incFirst a

theorem left_nonsmall (x : Fin l) (j : Fin 1001) (e : Fin p) (mem : e∈S.leftRoleRow x j) :
    S.small e=false := by
  have h := ((S.scheme.graph_left_role e x j).mp ((mem_bucket ..).mp mem).2).1
  change (!S.small e)=true at h
  cases d : S.small e <;> simp [d] at h ⊢

theorem right_nonsmall (x : Fin l) (j : Fin 1001) (e : Fin p) (mem : e∈S.rightRoleRow x j) :
    S.small e=false := by
  have h := ((S.scheme.graph_right_role e x j).mp ((mem_bucket ..).mp mem).2).1
  change (!S.small e)=true at h
  cases d : S.small e <;> simp [d] at h ⊢

theorem left_second_actual (x : Fin l) (j : Fin 1001) :
    rowMass ((S.roleRow x (leftIndex j)).filter C.second) C.incFinal =
    rowMass ((S.leftRoleRow x j).filter fun e => !C.take e) S.smallRoleWeight := by
  rw [rowMass_filter,rowMass_perm (S.left_role_perm x j),rowMass_map,rowMass_filter]
  apply rowMass_congr
  intro e em
  have off := left_nonsmall x j e em
  have h : S.isSmall (S.smallerInc e)=false := by simp only [isSmall,smaller_original,off]
  simp only [second,C.smaller_first e off,C.unchanged_large _ h,smallRoleWeight]

theorem right_second_actual (x : Fin l) (j : Fin 1001) :
    rowMass ((S.roleRow x (rightIndex j)).filter C.second) C.incFinal =
    rowMass (C.selectedRight x j) S.largeRoleWeight := by
  rw [rowMass_filter,rowMass_perm (S.right_role_perm x j),rowMass_map,selectedRight,rowMass_filter]
  apply rowMass_congr
  intro e em
  have off := right_nonsmall x j e em
  have h : S.isSmall (S.largerInc e)=false := by simp only [isSmall,larger_original,off]
  simp only [second,C.larger_first e off,C.unchanged_large _ h,largeRoleWeight,Bool.not_not]

theorem role_weight (x : Fin l) (i : RoleIndex) :
    rowMass ((S.roleRow x i).filter C.second) C.incFinal ≤
      (14:Rat)/25*rowMass (S.roleRow x i) S.incBase+1+
      (1:Rat)/1000*((S.roleRow x i).length:Rat) := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    change rowMass ((S.roleRow x (leftIndex j)).filter C.second) C.incFinal≤
      (14:Rat)/25*rowMass (S.roleRow x (leftIndex j)) S.incBase+1+
      (1:Rat)/1000*((S.roleRow x (leftIndex j)).length:Rat)
    rw [C.left_second_actual x j,rowMass_perm (S.left_role_perm x j),rowMass_map,
      (S.left_role_perm x j).length_eq,List.length_map]
    exact C.left_second_weight x j
  · intro j
    change rowMass ((S.roleRow x (rightIndex j)).filter C.second) C.incFinal≤
      (14:Rat)/25*rowMass (S.roleRow x (rightIndex j)) S.incBase+1+
      (1:Rat)/1000*((S.roleRow x (rightIndex j)).length:Rat)
    rw [C.right_second_actual x j,rowMass_perm (S.right_role_perm x j),rowMass_map,
      (S.right_role_perm x j).length_eq,List.length_map]
    exact C.right_second_weight x j

theorem large_second_weight (x : Fin l) :
    rowMass ((S.largeRow x).filter C.second) C.incFinal ≤
      (14:Rat)/25*rowMass (S.largeRow x) S.incBase+2002+
      (1:Rat)/1000*((S.largeRow x).length:Rat) := by
  let I := List.finRange (1001+1001)
  have sum := rowMass_le I _ _ (fun i _ => C.role_weight x i)
  have grouped (w : Fin (p+p)→Rat) :
      rowMass I (fun i => rowMass (S.roleRow x i) w)=rowMass (S.largeRow x) w :=
    rowMass_groups I (List.nodup_finRange _) _ _ w (fun _ _ => List.mem_finRange _)
  have num : rowMass I (fun i => ((S.roleRow x i).length:Rat))=((S.largeRow x).length:Rat) := by
    have hh := grouped (fun _ => 1)
    simp only [rowMass_const,Rat.one_mul] at hh
    exact hh
  have secondEq :
      rowMass I (fun i => rowMass ((S.roleRow x i).filter C.second) C.incFinal) =
      rowMass ((S.largeRow x).filter C.second) C.incFinal := by
    simp only [rowMass_filter]
    exact grouped _
  rw [secondEq,rowMass_add,rowMass_add,rowMass_scale,rowMass_const,rowMass_scale,
    grouped,num] at sum
  have sz : I.length=2002 := List.length_finRange
  rw [sz,Rat.one_mul] at sum
  exact sum

theorem second_weight (x : Fin l) :
    rowMass ((S.row x).filter C.second) C.incFinal ≤
      (14:Rat)/25*rowMass (S.row x) S.incBase+
      (2002+(168:Rat)/625)+(1:Rat)/1000*((S.row x).length:Rat) := by
  have small := C.small_second_bound x
  change rowMass ((S.smallRow x).filter C.second) C.incFinal≤_ at small
  have large := C.large_second_weight x
  have sum := rowMass_partition (S.row x) S.isSmall S.incBase
  change rowMass (S.row x) S.incBase=
    rowMass (S.smallRow x) S.incBase+rowMass (S.largeRow x) S.incBase at sum
  have second :
      rowMass ((S.row x).filter C.second) C.incFinal =
      rowMass ((S.smallRow x).filter C.second) C.incFinal+
      rowMass ((S.largeRow x).filter C.second) C.incFinal := by
    simp only [rowMass_filter]
    exact rowMass_partition (S.row x) S.isSmall _
  have count : ((S.largeRow x).length:Rat)≤((S.row x).length:Rat) :=
    Rat.natCast_le_natCast.mpr (List.length_filter_le _ _)
  have rebate := Rat.mul_le_mul_of_nonneg_left count (by grind : (0:Rat)≤1/1000)
  rw [second,sum]
  grind

end BHPT.SmallCore.SafePairs.Shares.Choice
