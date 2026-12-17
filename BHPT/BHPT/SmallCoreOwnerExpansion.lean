module
public import BHPT.SmallCoreOwnerUnion

@[expose] public section

/-! Convert the finite expansion score into the actual small-set
owner expansion, using canonical sublists of original labels. -/
namespace BHPT.SmallCore.DiffuseOwner
open SafePairs

def allExpansionScore (tr : List (Fin a)) (b : Nat) : Rat :=
  rowMass (List.range (b/expansionCeiling)) (fun j => expansionScore tr b (j+1))

theorem allExpansion_nonneg (tr : List (Fin a)) (b : Nat) :
    0≤allExpansionScore tr b := by
  have h j : 0≤expansionScore tr b (j+1) := by
    have g := rowMass_le (expansionTests b a (j+1)) (fun _ => 0)
      (fun t => hitAll t.2 (expansionFlags t.1) tr)
      (fun t _ => hitAll_nonneg t.2 (expansionFlags t.1) tr)
    rw [rowMass_const,Rat.zero_mul] at g
    exact g
  have g := rowMass_le (List.range (b/expansionCeiling)) (fun _ => 0)
    (fun j => expansionScore tr b (j+1)) (fun j _ => h j)
  rw [rowMass_const,Rat.zero_mul] at g
  exact g

theorem allExpansionBound (b : Nat) (bMin : ownerCutoff≤b)
    {R : ForestRun (b/100) (8*b)} (enough : R.enough (b/200)) :
    R.mean (fun tr => allExpansionScore tr b)≤(2:Rat)/probabilityBase := by
  unfold allExpansionScore
  rw [mean_test_sum]
  apply Rat.le_trans _ (expandBudget_small (b/expansionCeiling))
  apply rowMass_le
  intro j mem
  have h : j+1≤b/expansionCeiling := Nat.succ_le_of_lt (List.mem_range.mp mem)
  exact expansionScore_bound b bMin R enough (j+1) (by omega) (by
    have p := (Nat.le_div_iff_mul_le (by decide : 0<expansionCeiling)).mp h
    rwa [Nat.mul_comm] at p)

theorem sorted_subset {X : List (Fin b)} (nd : X.Nodup) :
    ((List.finRange b).filter fun i => decide (i∈X)).Perm X :=
  (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) nd).mpr (by intro i; simp)

theorem extend_sorted {K : List (Fin a)} (nd : K.Nodup) (j : Nat)
    (low : K.length≤j) (high : j≤a) :
    ∃ L : List (Fin a), L∈selections (List.finRange a) j ∧ K⊆L := by
  let rest := Hall.without (List.finRange a) K
  let add := rest.take (j-K.length)
  have length : K.length+rest.length=a := by
    have h := Hall.length_without (List.nodup_finRange _) nd (fun _ _ => List.mem_finRange _)
    simpa only [List.length_finRange] using h
  have ndAll : (K++add).Nodup := by
    apply Hall.disjoint_concat nd
    · exact (Hall.without_nodup (List.nodup_finRange _)).sublist (List.take_sublist _ _)
    · exact (List.take_sublist _ _).subset
  have exactLen : (K++add).length=j := by
    rw [List.length_append,List.length_take,Nat.min_eq_left (by omega)]
    omega
  let L := (List.finRange a).filter fun x => decide (x∈K++add)
  have perm : L.Perm (K++add) := sorted_subset ndAll
  have h := perm.length_eq.trans exactLen
  have sub : L.Sublist (List.finRange a) := List.filter_sublist
  have it := selections_cover sub
  rw [h] at it
  exact ⟨L,it,fun x h => perm.symm.mem_iff.mp (List.mem_append_left _ h)⟩

theorem score_enforces_expansion {tr : List (Fin (b/100))}
    (size : tr.length=8*b) (good : allExpansionScore tr b<1)
    (X : List (Fin b)) (distinct : X.Nodup) (small : expansionCeiling*X.length≤b) :
    3*X.length≤(neighborSet tr X).length := by
  let Y := (List.finRange b).filter fun x => decide (x∈X)
  have rowN := sorted_subset distinct
  have len : Y.length=X.length := rowN.length_eq
  have same : neighborSet tr Y=neighborSet tr X := by
    unfold neighborSet
    apply List.filter_congr
    intro e _
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,decide_eq_true_eq]
    exact ⟨fun ⟨y,ym,f⟩ => ⟨y,rowN.mem_iff.mp ym,f⟩,
      fun ⟨y,ym,f⟩ => ⟨y,rowN.mem_iff.mpr ym,f⟩⟩
  have ym := selections_cover (L:=List.finRange b) (A:=Y) List.filter_sublist
  rw [len] at ym
  by_cases empty : X.length=0
  · omega
  · have jPos : 0<X.length := by omega
    have jSmall : X.length≤b/expansionCeiling := by
      apply (Nat.le_div_iff_mul_le (by decide : 0<expansionCeiling)).mpr
      rwa [Nat.mul_comm]
    by_cases okay : 3*X.length≤(neighborSet tr X).length
    · exact okay
    · have U : (neighborSet tr X).Nodup := (List.nodup_finRange _).filter _
      have top : 3*X.length≤b/100 := by
        unfold expansionCeiling at small
        omega
      obtain ⟨K,km,fits⟩ := extend_sorted U (3*X.length) (by omega) top
      have det : (Y,K)∈expansionTests b (b/100) X.length :=
        List.mem_flatMap.mpr ⟨Y,ym,List.mem_map.mpr ⟨K,km,rfl⟩⟩
      have fires := expansion_event size Y K (by rw [same]; exact fits)
      have stock := test_not_too_large (expansionTests b (b/100) X.length)
        (fun t => hitAll t.2 (expansionFlags t.1) tr)
        (fun t _ => hitAll_nonneg t.2 (expansionFlags t.1) tr) (Y,K) det
      change hitAll K (expansionFlags Y) tr≤expansionScore tr b X.length at stock
      rw [fires] at stock
      have which : X.length-1∈List.range (b/expansionCeiling) := List.mem_range.mpr (by omega)
      have row := test_not_too_large (List.range (b/expansionCeiling))
        (fun j => expansionScore tr b (j+1))
        (fun j _ => by
          have h := rowMass_le (expansionTests b (b/100) (j+1)) (fun _ => 0)
            (fun t => hitAll t.2 (expansionFlags t.1) tr)
            (fun t _ => hitAll_nonneg t.2 (expansionFlags t.1) tr)
          rwa [rowMass_const,Rat.zero_mul] at h) (X.length-1) which
      rw [show X.length-1+1=X.length by omega] at row
      grind [allExpansionScore]

end BHPT.SmallCore.DiffuseOwner
