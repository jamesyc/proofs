module
public import BHPT.SmallCoreHeavyFinish

@[expose] public section
namespace BHPT.SmallCore.Heavy
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure
open DiffuseOwner DiffuseOwner.SampleSchedule DiffuseOwner.SampleSchedule.Plan Weighted.Hybrid.TinyTape
variable {F : Family b} {T R : Nat} {A : Source F T R}

/-- Rule for charging an original guest at a specified list of original sites. -/
def localFee (i : Fin b) (U : List (Fin (F i).order)) (s : Task F 1 4) : Rat :=
  if e : s.read.guest=i then if (e ▸ s.original)∈U then (s.increment 3:Rat) else 0 else 0

theorem fee0 (i : Fin b) (U : List (Fin (F i).order)) (s : Task F 1 4) :
    0≤localFee i U s := by
  unfold localFee
  split <;> first | decide | split <;> first | decide | exact Rat.natCast_nonneg

namespace Phases
variable (P : Phases A)

theorem local_bill (i : Fin b) (U : List (Fin (F i).order)) (nd : U.Nodup) :
    rowMass (P.stream false) (localFee i U)≤(mass U (tipCount (F i)):Rat) := by
  let w (v : Fin (F i).order) := (tipCount (F i) v:Rat)
  let chosen := (P.part false i).filter fun u => decide (u∈U)
  let cost := rowMass chosen w
  have each (j : Fin b) :
      rowMass ((P.part false j).map (A.task false j)) (localFee i U)≤
        if i=j then cost else 0 := by
    rw [rowMass_map]
    by_cases eq : j=i
    · subst j
      rw [ite_eq_left rfl]
      unfold cost chosen
      rw [rowMass_filter]
      apply rowMass_le
      intro v _
      unfold localFee
      rw [dite_eq_left (show (A.task false i v).read.guest=i from rfl)]
      change (if v∈U then (A.goodTips i v:Rat) else 0)≤_
      simp only [decide_eq_true_eq]
      by_cases vm : v∈U
      · rw [ite_eq_left vm,ite_eq_left vm]
        exact Rat.natCast_le_natCast.mpr (by unfold Source.goodTips;split <;> omega)
      · rw [ite_eq_right vm,ite_eq_right vm]
        exact Rat.le_refl
    · rw [ite_eq_right (Ne.symm eq)]
      rw [rowMass_congr _ _ (fun _ => 0) (fun v _ => by
        unfold localFee
        rw [dite_eq_right (show (A.task false j v).read.guest≠i from eq)]),rowMass_const,Rat.zero_mul]
      exact Rat.le_refl
  have complete := rowMass_le (List.finRange b) _ _ (fun j _ => each j)
  rw [rowMass_point _ (List.nodup_finRange _),ite_eq_left (List.mem_finRange i)] at complete
  rw [stream,SampleFactorial.rowMass_flatMap]
  apply Rat.le_trans complete
  have nd' : (P.part false i).Nodup :=
    (order_distinct (F i) (A.root i) (A.seed.live i)).sublist (P.part_sub false i)
  have k := SiteInventory.mass_subset (nd'.filter (fun u => decide (u∈U))) nd
    (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2) w (fun _ _ => Rat.natCast_nonneg)
  unfold w at k
  rw [rowMass_nat U] at k
  exact k

theorem full_log {S : Ledger F 4} {xs : List (Fin b)}
    (first : Trace A.layout .directed A.start (P.stream true) xs S)
    (H : P.Finished S (P.stream false)) :
    Trace A.layout .directed A.start P.all (xs++H.hosts) H.dest :=
  history_join first H.trace

theorem log_mem {S : Ledger F 4} (H : P.Finished S (P.stream false))
    (e : Entry A) (m : e∈H.entered) : e.step∈P.stream false := by
  rw [←H.bill]
  exact List.mem_map.mpr ⟨e,m,rfl⟩

theorem guest_bill {S : Ledger F 4} (H : P.Finished S (P.stream false)) (i : Fin b) :
    rowMass (H.entered.map Entry.fee) (fun c => c.guestFee i) ≤ (101:Rat)/100*exactMean F := by
  have q := Rat.le_trans (P.local_bill i (F i).coreLabels ((List.nodup_finRange _).filter _))
    (A.guest_tips i)
  rw [←H.bill,rowMass_map] at q
  rw [rowMass_map]
  apply Rat.le_trans _ q
  apply (fun {x y : Rat} (eq : x=y) => (show x≤y by rw [eq];exact Rat.le_refl))
  apply rowMass_congr
  intro e m
  change (if e.step.read.guest=i then (e.step.increment 3:Rat) else 0)=_
  obtain ⟨j,u,um,eq⟩ := (P.stream_iff false _).mp (P.log_mem H e m)
  rw [eq]
  have orig := (A.off _ _ ((P.part_sub false j).subset um)).1
  unfold localFee
  by_cases q : j=i
  · subst j
    have y : (A.task false i u).read.guest=i := rfl
    rw [dite_eq_left y,ite_eq_left y]
    change _=if u∈(F i).coreLabels then ((A.task false i u).increment 3:Rat) else 0
    rw [ite_eq_left orig]
  · have y : (A.task false j u).read.guest≠i := q
    rw [dite_eq_right y,ite_eq_right y]

end Phases
end BHPT.SmallCore.Heavy
