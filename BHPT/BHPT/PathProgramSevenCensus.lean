module
public import BHPT.PathProgramEndpointGroups
public import BHPT.PathProgramOpening
public import BHPT.PathProgramMarkWatches

@[expose] public section

/-! Canonical interpretation of the J₂ endpoints before C. Outside J₂,
every actual crop is an eleven-crop, including all J0/J1 rows. -/
namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG CPanel CPrecharge PinColor PinMerge
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {ζ ε π : Rat}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (E : Exterior A.C n)
local notation "V" => Fin (hostOrder n)

theorem actual_seven_length_iff (a : CropAddress A.C) :
    lengthAt a=7 ↔ a.1∈A.rows.third := by
  unfold lengthAt
  rw [(A.counts a.1).2 a.2]
  by_cases h : a.1∈A.rows.third
  · simp [Groups.shape,h,CropKind.length]
  · simp [Groups.shape,h,CropKind.length]

theorem raw_seven_matching (i : Fin g) (x : V) :
    x∈rawSeven E i ↔ (i∈A.rows.third ∧ i∈OddActual.anchored E x) := by
  by_cases h : i∈A.rows.third
  · have p := raw_seven_ends E i (fun a=>(A.actual_seven_length_iff ⟨i,a⟩).mpr h)
    rw [p.mem_iff,in_all_row_ends]
    simp only [h,true_and]
  · have e : rawSeven E i=[] := by
      unfold rawSeven
      have f : (realAddresses A.C).filter (rowSeven i)=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro a _
        intro m
        obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp m
        exact h ((beq_iff_eq.mp p) ▸ ((A.actual_seven_length_iff a).mp (beq_iff_eq.mp q)))
      rw [f]
      rfl
    simp [e,h]

theorem raw_seven_size_exact (i : Fin g) :
    (rawSeven E i).length=if i∈A.rows.third then 2*U.rows n else 0 := by
  by_cases h : i∈A.rows.third
  · have p := raw_seven_ends E i (fun a=>(A.actual_seven_length_iff ⟨i,a⟩).mpr h)
    have count : (A.C i).count=U.rows n := (A.counts i).1.trans ((A.rows.in_third h).1.trans A.keep.2.1)
    rw [p.length_eq,ite_eq_left h,allRowEnds,List.length_map,OddActual.tipList,List.length_flatMap]
    simp only [List.map_const',List.length_cons,List.length_nil,List.sum_replicate_nat,List.length_finRange]
    omega
  · rw [ite_eq_right h]
    apply List.length_eq_zero_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x m
    exact h ((A.raw_seven_matching E i x).mp m).1

theorem seven_group_incidence (x : V) :
    endIncidence x (allSevenPairs E)=
      A.rows.third.countP (fun i=>decide (i∈OddActual.anchored E x)) :=
  group_incidence E A.rows.third
    (Groups.asked_unique (J:=A.rows) (.inr (.inr (.inl rfl))))
    (fun a=>lengthAt a==7) (fun a=>beq_iff_eq.trans (A.actual_seven_length_iff a)) x

theorem raw_seven_city_column (x : V) (watch : Fin g→Bool) :
    (List.finRange g).countP (fun i=>decide (x∈rawSeven E i) && watch i) =
      A.rows.third.countP (fun i=>decide (i∈OddActual.anchored E x) && watch i) := by
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
    ((Groups.asked_unique (J:=A.rows) (.inr (.inr (.inl rfl)))).filter _)).mpr
  intro i
  simp only [List.mem_filter,List.mem_finRange,true_and,Bool.and_eq_true_iff,decide_eq_true_eq,
    A.raw_seven_matching E i x,and_assoc]

end BHPT.AtomPrep.Parity.PathOpening
