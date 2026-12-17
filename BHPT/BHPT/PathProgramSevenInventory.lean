module
public import BHPT.PathProgramLaunchRoster

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG CPanel CPrecharge PinColor PinMerge
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {ζ ε π : Rat}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
local notation "N" => (hostOrder n)

theorem original_seven_inventory {i : Fin g} (hi : i∈A.rows.third) :
    (Sweep.originalSevens (C:=A.C) i).length=U.rows n := by
  unfold Sweep.originalSevens
  have full : (List.finRange (A.C i).count).filter (fun j=>decide (originalLength (⟨i,j⟩ : CropAddress A.C)=7))=
      List.finRange (A.C i).count :=
    List.filter_eq_self.mpr (fun a _=>decide_eq_true ((A.actual_seven_length_iff ⟨i,a⟩).mpr hi))
  rw [full,List.length_finRange,(A.counts i).1,(A.rows.in_third hi).1,A.keep.2.1]

theorem total_original_sevens :
    ((realAddresses A.C).filter (fun a=>lengthAt a==7)).length=U.short n*U.rows n := by
  let group : List (CropAddress A.C) :=
    A.rows.third.flatMap (fun i=>(List.finRange (A.C i).count).map (fun a=>(⟨i,a⟩ : CropAddress A.C)))
  have d : group.Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨?_,?_⟩
    · intro i _
      apply List.pairwise_map.mpr
      apply (List.nodup_finRange (A.C i).count).imp
      intro a b ne e
      exact ne (eq_of_heq (Sigma.mk.inj e).2)
    apply A.thirdUnique.imp
    intro i j ne a ma b mb e
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ma
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp mb
    exact ne (congrArg Sigma.fst e)
  have real : (realAddresses A.C).Nodup := ticket_nodup A.C
  have paired : ((realAddresses A.C).filter (fun a=>lengthAt a==7)).Perm group := by
    apply (List.perm_ext_iff_of_nodup (real.filter _) d).mpr
    intro a
    rw [List.mem_filter,beq_iff_eq,A.actual_seven_length_iff]
    constructor
    · intro h
      exact List.mem_flatMap.mpr ⟨a.1,h.2,List.mem_map.mpr ⟨a.2,List.mem_finRange _,by cases a;rfl⟩⟩
    · intro h
      obtain ⟨i,mi,ha⟩ := List.mem_flatMap.mp h
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
      exact ⟨real_mem _,mi⟩
  rw [paired.length_eq]
  unfold group
  rw [List.length_flatMap]
  have data : (A.rows.third.map fun i=>((List.finRange (A.C i).count).map (fun a=>(⟨i,a⟩ : CropAddress A.C))).length)=
      A.rows.third.map (fun _=>U.rows n) := by
    apply List.map_congr_left
    intro i hi
    rw [List.length_map,List.length_finRange,(A.counts i).1,(A.rows.in_third hi).1,A.keep.2.1]
  rw [data,DegreeLedger.sum_map_const,A.third]
  exact Nat.mul_comm ..

end BHPT.AtomPrep.Parity.PathOpening
