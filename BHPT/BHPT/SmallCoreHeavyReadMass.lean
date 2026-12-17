module
public import BHPT.SmallCoreHeavyBills

@[expose] public section
namespace BHPT.SmallCore.Heavy
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure
open DiffuseOwner DiffuseOwner.SampleSchedule DiffuseOwner.SampleSchedule.Plan Weighted.Hybrid.TinyTape
variable {F : Family b} {T R : Nat} {A : Source F T R}
namespace Phases
variable (P : Phases A)

theorem good_mass (tag : Bool) (i : Fin b) :
    rowMass ((P.part tag i).map (A.task tag i)) (fun s => (s.increment 3:Rat)) =
      A.goodMass i (P.part tag i) := by
  rw [rowMass_map,Source.goodMass,rowMass_filter]
  apply rowMass_congr
  intro u _
  change (A.goodTips i u:Rat)=_
  unfold Source.goodTips
  split <;> simp_all only [Rat.natCast_ofNat]

theorem all_good_mass :
    rowMass P.all (fun s => (s.increment 3:Rat)) =
      rowMass (List.finRange b) (fun i => A.goodMass i (A.unplaced i)) := by
  rw [all,Internal.Moments.row_append,stream,stream,SampleFactorial.rowMass_flatMap,SampleFactorial.rowMass_flatMap,
    ←rowMass_add]
  apply rowMass_congr
  intro i _
  rw [P.good_mass true,P.good_mass false,P.split i]
  simp only [Source.goodMass,List.filter_append,Internal.Moments.row_append,part,ite_true,Bool.false_eq_true,ite_false]

theorem guest_exact (i : Fin b) :
    SampleFactorial.guestMass ((P.stream true).map Task.read) i * (2*precision R*exactMean F) =
      A.goodMass i (P.front i) := by
  let fee := 2*precision R*exactMean F
  have pos : 0<fee := Rat.mul_pos (Rat.mul_pos (by decide) A.p0) A.t0
  have block (j : Fin b) (_ : j∈List.finRange b) :
      rowMass ((P.part true j).map (A.task true j))
      (fun s => fee*(if s.read.guest=i then s.read.weight else 0)) =
      (if i=j then A.goodMass i (P.front i) else 0) := by
    by_cases e : j=i
    · subst j
      rw [ite_eq_left rfl]
      change _ = A.goodMass i (P.part true i)
      rw [←P.good_mass]
      apply rowMass_congr
      intro s sm
      obtain ⟨u,um,rfl⟩ := List.mem_map.mp sm
      change fee * (if i=i then (A.read i u).weight else 0)=(A.goodTips i u:Rat)
      rw [ite_eq_left rfl,A.read_exact _ _ ((P.part_sub true i).subset um),Rat.mul_comm]
      exact Rat.div_mul_cancel (Rat.ne_of_gt pos)
    · rw [ite_eq_right (Ne.symm e)]
      rw [rowMass_map]
      exact (rowMass_congr _ _ (fun _ => 0) (fun u _ => by
        change fee*(if j=i then _ else 0)=0
        rw [ite_eq_right e,Rat.mul_zero])).trans (by rw [rowMass_const,Rat.zero_mul])
  unfold SampleFactorial.guestMass
  rw [Rat.mul_comm,←rowMass_scale,rowMass_map,stream,SampleFactorial.rowMass_flatMap,
    rowMass_congr _ _ _ block,rowMass_point _ (List.nodup_finRange _)]
  simp only [List.mem_finRange,ite_true]

theorem front_range (lower : ∀ i,sampleAlpha*exactMean F≤A.goodMass i (P.front i)) :
    2560 ≤ expansionMass (precision R) ∧
    ∀ i,expansionMass (precision R) ≤ SampleFactorial.guestMass ((P.stream true).map Task.read) i ∧
       SampleFactorial.guestMass ((P.stream true).map Task.read) i ≤
        (1001:Rat)/1000*expansionMass (precision R) := by
  have pos := Rat.mul_pos (show (0:Rat)<2 by decide) A.p0
  have α : 0≤sampleAlpha := by decide +kernel
  have e : expansionMass (precision R)*(2*precision R)=sampleAlpha :=
    Rat.div_mul_cancel (Rat.ne_of_gt pos)
  have tiny := A.small
  constructor
  · apply Rat.le_of_mul_le_mul_right _ pos
    rw [e]
    grind
  intro i
  have f := Rat.mul_pos pos A.t0
  constructor
  · apply Rat.le_of_mul_le_mul_right _ f
    rw [P.guest_exact,←Rat.mul_assoc,e]
    exact lower i
  · apply Rat.le_of_mul_le_mul_right _ f
    rw [P.guest_exact,Rat.mul_assoc,←Rat.mul_assoc (expansionMass _),e,←Rat.mul_assoc]
    exact Rat.le_trans (P.cap i) (Rat.mul_le_mul_of_nonneg_right
      (by grind) (Rat.le_of_lt A.t0))

end Phases
end BHPT.SmallCore.Heavy
