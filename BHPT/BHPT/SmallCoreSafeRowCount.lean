module
public import BHPT.SmallCoreSafeRowWeight

@[expose] public section

/-! Deliver the actual simultaneously safe, balanced block rows:
physical degree, row drift, and weighted second-side demand. -/
namespace BHPT.SmallCore.SafePairs.Shares.Choice

variable {l p : Nat} {S : Shares l p} (C : S.Choice)

def incSafe (a : Fin (p+p)) : Bool := decide (C.safe (S.pairs.incidence.left a))

def safeRow (x : Fin l) : List (Fin (p+p)) := (S.row x).filter C.incSafe

theorem left_safe_count (x : Fin l) (j : Fin 1001) :
    ((S.roleRow x (leftIndex j)).filter C.incSafe).length = (C.selectedLeft x j).length := by
  rw [((S.left_role_perm x j).filter C.incSafe).length_eq,List.filter_map,List.length_map,selectedLeft]
  apply congrArg List.length
  apply List.filter_congr
  intro e em
  have off := left_nonsmall x j e em
  simp only [Function.comp_def,incSafe,smaller_original,safe,off,Bool.false_eq_true,false_or,take]

theorem right_safe_count (x : Fin l) (j : Fin 1001) :
    ((S.roleRow x (rightIndex j)).filter C.incSafe).length = (C.selectedRight x j).length := by
  rw [((S.right_role_perm x j).filter C.incSafe).length_eq,List.filter_map,List.length_map,selectedRight]
  apply congrArg List.length
  apply List.filter_congr
  intro e em
  have off := right_nonsmall x j e em
  simp only [Function.comp_def,incSafe,larger_original,safe,off,Bool.false_eq_true,false_or,take]

theorem role_safe_lower (x : Fin l) (i : RoleIndex) :
    (14:Rat)/25*((S.roleRow x i).length:Rat)-1≤
      (((S.roleRow x i).filter C.incSafe).length:Rat) := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    change (14:Rat)/25*((S.roleRow x (leftIndex j)).length:Rat)-1≤
      (((S.roleRow x (leftIndex j)).filter C.incSafe).length:Rat)
    rw [C.left_safe_count x j,(S.left_role_perm x j).length_eq,List.length_map]
    exact (C.leftQuota x j).1
  · intro j
    change (14:Rat)/25*((S.roleRow x (rightIndex j)).length:Rat)-1≤
      (((S.roleRow x (rightIndex j)).filter C.incSafe).length:Rat)
    rw [C.right_safe_count x j,(S.right_role_perm x j).length_eq,List.length_map]
    exact (C.rightQuota x j).1

theorem safe_large_lower (x : Fin l) :
    (14:Rat)/25*((S.largeRow x).length:Rat)-2002≤
      (((S.largeRow x).filter C.incSafe).length:Rat) := by
  let I := List.finRange (1001+1001)
  have sum := rowMass_le I _ _ (fun i _ => C.role_safe_lower x i)
  have grouped (w : Fin (p+p)→Rat) :
      rowMass I (fun i => rowMass (S.roleRow x i) w)=rowMass (S.largeRow x) w :=
    rowMass_groups I (List.nodup_finRange _) _ _ w (fun _ _ => List.mem_finRange _)
  have num : rowMass I (fun i => ((S.roleRow x i).length:Rat))=((S.largeRow x).length:Rat) := by
    have hh := grouped (fun _ => 1)
    simp only [rowMass_const,Rat.one_mul] at hh
    exact hh
  have safeEq :
      rowMass I (fun i => (((S.roleRow x i).filter C.incSafe).length:Rat)) =
      (((S.largeRow x).filter C.incSafe).length:Rat) := by
    have hh (L : List (Fin (p+p))) : ((L.filter C.incSafe).length:Rat) =
        rowMass L (fun a => if C.incSafe a then 1 else 0) := by
      rw [←rowMass_filter,rowMass_const,Rat.one_mul]
    simp only [hh]
    exact grouped _
  have expr : (fun i : RoleIndex => (14:Rat)/25*((S.roleRow x i).length:Rat)-1) =
      fun i => (14:Rat)/25*((S.roleRow x i).length:Rat)+(-1) := by
    funext i
    grind
  rw [expr,rowMass_add,rowMass_scale,num,rowMass_const,safeEq] at sum
  have sz : I.length=2002 := List.length_finRange
  rw [sz] at sum
  grind

theorem small_all_safe (x : Fin l) : (S.smallRow x).filter C.incSafe=S.smallRow x := by
  apply List.filter_eq_self.mpr
  intro e em
  have on := (List.mem_filter.mp em).2
  exact decide_eq_true (Or.inl on)

theorem safe_lower (x : Fin l) :
    (14:Rat)/25*((S.row x).length:Rat)-2002≤((C.safeRow x).length:Rat) := by
  have h := C.safe_large_lower x
  have joined := Graph.length_filter_split (S.row x) S.isSmall
  change (S.smallRow x).length+(S.largeRow x).length=(S.row x).length at joined
  have separate :
      (C.safeRow x).length=((S.smallRow x).filter C.incSafe).length+
        ((S.largeRow x).filter C.incSafe).length := by
    have part := Graph.length_filter_split (C.safeRow x) S.isSmall
    unfold safeRow smallRow largeRow at *
    rw [List.filter_filter,List.filter_filter] at part ⊢
    have ren (A B : Fin (p+p)→Bool) : (fun e : Fin (p+p) => A e && B e)=(fun e => B e && A e) := by
      funext e
      exact Bool.and_comm _ _
    rw [ren C.incSafe S.isSmall,ren C.incSafe (fun a => !S.isSmall a)]
    exact part.symm
  rw [C.small_all_safe x] at separate
  have d := congrArg (fun z : Nat => (z:Rat)) joined
  have e := congrArg (fun z : Nat => (z:Rat)) separate
  push_cast at d e
  have pos : (0:Rat)≤((S.smallRow x).length:Rat) := Rat.natCast_nonneg
  grind

theorem safe_block_density (x : Fin l) (order : 100000≤l) (near : l≤(S.row x).length+3) :
    53*l≤100*(C.safeRow x).length := by
  apply Rat.natCast_le_natCast.mp
  have n := Rat.natCast_le_natCast.mpr near
  have o := Rat.natCast_le_natCast.mpr order
  have h := C.safe_lower x
  push_cast at n o ⊢
  grind

end BHPT.SmallCore.SafePairs.Shares.Choice
