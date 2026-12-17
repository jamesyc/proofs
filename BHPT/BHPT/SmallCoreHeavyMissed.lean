module
public import BHPT.SmallCoreHeavyPredecessors

@[expose] public section
namespace BHPT.SmallCore.Heavy
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure
open DiffuseOwner DiffuseOwner.SampleSchedule DiffuseOwner.SampleSchedule.Plan Weighted.Hybrid.TinyTape
variable {F : Family b} {T R : Nat} {A : Source F T R}
open RegularGreedy
namespace Phases
variable (P : Phases A)

theorem omitted_entry (e : Entry A) (m : e.step∈P.stream false) (x : Fin b) :
    (if !allowedAt x e.move then (e.move.weight:Rat) else 0)≤
      e.fee.missedFee .directed x := by
  have non : 0≤e.fee.missedFee .directed x := by
    unfold Charge.missedFee
    split
    · exact e.fee.nonneg
    · exact Rat.le_refl
  split
  next miss =>
    have no : x∉e.menu := by intro h;simp [allowedAt,Entry.move,h] at miss
    by_cases pos : 0<e.step.increment 3
    · have empty : e.step.active=[] := by
        obtain ⟨i,u,_,eq⟩ := (P.stream_iff false _).mp m
        rw [eq] at pos ⊢
        change 0<A.goodTips i u at pos
        by_cases h : A.ok i u=true
        · simp [Source.task,h]
        · simp [Source.goodTips,h] at pos
      have banned : x∈e.fee.before.coreBans e.fee.guest e.fee.vertex .directed := by
        by_cases bad : x∈e.state.block.coreBans e.step.read.guest e.step.original .directed
        · exact bad
        apply False.elim
        apply no
        change x∈maskForest (e.step.base A.layout)
          (e.state.block.coreBans e.step.read.guest e.step.original .directed++
            LoadCaps.guard e.state.usage e.step.active e.step.cap)
        rw [A.everywhere,empty]
        exact mem_maskForest.mpr ⟨List.mem_finRange _,by simp [LoadCaps.guard,bad]⟩
      rw [Charge.missedFee,ite_eq_left banned]
      exact Rat.le_refl
    · have z : e.move.weight=0 := Nat.eq_zero_of_not_pos pos
      rw [z]
      exact non
  next => exact non

private theorem price (A : Source F T R) :
    (b:Rat)*exactMean F/(1000*(R:Rat)^40)≤precision R*exactMean F*(b:Rat) := by
  have r : 0<(R:Rat) := Rat.natCast_pos.mpr A.r0
  have den : 0<1000*(R:Rat)^40 := Rat.mul_pos (by decide) (Rat.pow_pos r)
  have low : (R:Rat)≤1000*(R:Rat)^40 := by
    have h := Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right A.r0 (by decide : 1≤40))
    push_cast at h
    rw [Rat.pow_one] at h
    grind
  have w0 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt A.p0) (Rat.le_of_lt A.t0))
    (Rat.natCast_nonneg (a:=b))
  have right := Rat.mul_le_mul_of_nonneg_left low w0
  apply Rat.le_of_mul_le_mul_right _ den
  rw [Rat.div_mul_cancel (Rat.ne_of_gt den)]
  have cancel : precision R*(R:Rat)=1 := Rat.inv_mul_cancel _ (Rat.ne_of_gt r)
  have j : (b:Rat)*exactMean F=precision R*exactMean F*(b:Rat)*(R:Rat) := by
    rw [Rat.mul_comm _ (R:Rat),←Rat.mul_assoc,←Rat.mul_assoc,Rat.mul_comm (R:Rat),
      cancel,Rat.one_mul,Rat.mul_comm]
  exact Rat.le_trans (by rw [←j];exact Rat.le_refl) right

theorem missed {S : Ledger F 4} {xs : List (Fin b)}
    (first : Trace A.layout .directed A.start (P.stream true) xs S)
    (H : P.Finished S (P.stream false)) (x : Fin b) :
    (omitted (H.entered.map Entry.move) (allowedAt x):Rat)≤precision R*exactMean F*(b:Rat) := by
  have tr := P.full_log first H
  obtain ⟨live,users,degree⟩ := A.physical_pressure P tr (fun _ m => m) H.caps H.cost
  have mono : ∀ c∈H.entered.map Entry.fee,c.before.Extends H.dest.block := by
    intro c cm
    obtain ⟨e,em,rfl⟩ := List.mem_map.mp cm
    obtain ⟨_,_,_,_,_,_,ext⟩ := H.actual e em
    exact ext
  have cap := Charge.paper_fixed_host (H.entered.map Entry.fee) H.dest.block .directed x mono
    R T b A.big A.micro (exactMean F) (Rat.le_of_lt A.t0)
    (fun i => Rat.le_trans (P.guest_bill H i) (by have t:=A.t0;grind))
    (P.predecessor_cost first H)
    (fun i => Nat.le_trans (H.dest.block.occupied_core_count live i) (A.cores i))
    (users x) (by intro O e;cases e) (degree x)
  apply Rat.le_trans _ (Rat.le_trans cap (price A))
  rw [omitted,weight,←rowMass_nat,rowMass_filter,rowMass_map,rowMass_map]
  exact rowMass_le _ _ _ (fun e em => P.omitted_entry e (P.log_mem H e em) x)

end Phases
end BHPT.SmallCore.Heavy
