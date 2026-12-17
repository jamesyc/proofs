module
public import BHPT.SmallCoreHeavyPhases

@[expose] public section

/-! All four registers are re-counted on the actual physical prefix.
In particular the sample and later vertices draw from a single degree
and future-child budget, not two copies of that budget. -/
namespace BHPT.SmallCore.Heavy
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure
open DiffuseOwner DiffuseOwner.SampleSchedule DiffuseOwner.SampleSchedule.Plan Weighted.Hybrid.TinyTape
variable {F : Family b} {T R : Nat} {A : Source F T R}
namespace Phases
variable (P : Phases A)
variable {L : List (Task F 1 4)} {X : Ledger F 4} {xs : List (Fin b)}

theorem total_eq (tr : Trace A.layout .directed A.start L xs X) (j : Fin 4) :
    total X.usage j=mass L (fun s => s.increment j) := by
  rw [tr.total_charge]
  have h : total A.start.usage j=0 := by
    change mass (List.finRange b) (fun _ => 0)=0
    rw [mass_const,Nat.zero_mul]
  rw [h,Nat.zero_add]

theorem good_bills (tr : Trace A.layout .directed A.start L xs X) (sub : L⊆P.all) :
    (total X.usage 3:Rat)≤(b:Rat)*((101:Rat)/100*exactMean F) := by
  rw [total_eq tr]
  apply PrefixBills.native_bill_of_ids (PrefixBills.ids_nodup tr) 3
    (fun i => (F i).coreLabels) (fun _ => (List.nodup_finRange _).filter _)
    (fun z => tipCount (F z.1) z.2)
  · intro s sm _
    obtain ⟨tag,i,u,um,rfl⟩ := P.genuine _ (sub sm)
    refine ⟨(A.off i u um).1,?_⟩
    change A.goodTips i u≤tipCount (F i) u
    unfold Source.goodTips
    split <;> omega
  · intro i
    rw [rowMass_nat]
    exact A.guest_tips i

theorem sample_bills (tr : Trace A.layout .directed A.start L xs X) (sub : L⊆P.stream true) :
    (total X.usage 3:Rat)≤(b:Rat)*((sampleAlpha+2*precision R)*exactMean F) := by
  rw [total_eq tr]
  apply PrefixBills.native_bill_of_ids (PrefixBills.ids_nodup tr) 3
    (fun i => (P.part true i).filter (A.ok i))
    (fun i => ((P.part_sub true i).nodup (order_distinct _ _ _)).filter _)
    (fun z => tipCount (F z.1) z.2)
  · intro s sm pos
    obtain ⟨i,u,um,rfl⟩ := (P.stream_iff _ _).mp (sub sm)
    change 0<A.goodTips i u at pos
    change u∈(P.part true i).filter (A.ok i) ∧ A.goodTips i u≤tipCount (F i) u
    unfold Source.goodTips at *
    split at pos
    · rename_i h
      exact ⟨List.mem_filter.mpr ⟨um,h⟩,by rw [ite_eq_left h];exact Nat.le_refl _⟩
    · omega
  · exact P.cap

theorem all_bills (tr : Trace A.layout .directed A.start L xs X) (sub : L⊆P.all) :
    total X.usage 0≤2*b*T ∧
    (total X.usage 1:Rat)≤(b:Rat)*((101:Rat)/100*exactMean F) ∧
    (total X.usage 2:Rat)≤(b:Rat)*(4*exactMean F/(R:Rat)^4) := by
  simp only [total_eq tr]
  have distinct := PrefixBills.ids_nodup tr
  refine ⟨PrefixBills.degree_bill_of_ids distinct 0 T A.cores ?_,?_,?_⟩
  · intro s sm
    obtain ⟨tag,i,u,um,rfl⟩ := P.genuine _ (sub sm)
    exact ⟨(A.off i u um).1,Nat.le_refl _⟩
  · apply PrefixBills.native_bill_of_ids distinct 1 (fun i => A.unplaced i)
      (fun _ => order_distinct _ _ _) (fun z => A.later z.1 z.2)
    · intro s sm _
      obtain ⟨tag,i,u,um,rfl⟩ := P.genuine _ (sub sm)
      exact ⟨um,Nat.le_refl _⟩
    · exact fun i => A.later_total _ _ (order_distinct _ _ _)
  · apply PrefixBills.native_bill_of_ids distinct 2
      (fun i => (A.unplaced i).filter fun u => !A.ok i u)
      (fun _ => (order_distinct _ _ _).filter _) (fun z => tipCount (F z.1) z.2)
    · intro s sm pos
      obtain ⟨tag,i,u,um,rfl⟩ := P.genuine _ (sub sm)
      change 0<(if A.ok i u then 0 else tipCount (F i) u) at pos
      refine ⟨List.mem_filter.mpr ⟨um,?_⟩,?_⟩
      · change (!A.ok i u)=true
        cases h : A.ok i u <;> simp [h] at *
      · change (if A.ok i u then 0 else tipCount (F i) u)≤tipCount (F i) u
        split <;> omega
    · exact A.bad_bound

end Phases
end BHPT.SmallCore.Heavy
