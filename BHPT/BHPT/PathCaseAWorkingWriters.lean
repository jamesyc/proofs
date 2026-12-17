module
public import BHPT.PathCaseAWorkingMarginals
public import BHPT.AtomDecompAIwriters

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.PathJointBook
open Coins Nibble Binary AtomDecomposition PathCase.PTilt
variable {v g n A : Nat} {H : List (HubPlacement v g)} {δ M κ : Rat} {V : LoadProfile v}
    {B : RosterJointBook H n A δ M V} {I : Input v} (Q : PathJointBook B I)
    (δ0 : 0<δ/2) (δ1 : δ/2≤1) (M1 : 1≤M+δ/2)
    (κ0 : 0<κ) (gap : κ+5*PinFill.base v A (M+δ/2)≤δ/2)
    (shallow : ∀ y,Box (2*I.shift y) (δ/2))

private theorem path_gap_implies (gap : κ+5*PinFill.base v A (M+δ/2)≤δ/2)
    (M1 : 1≤M+δ/2) (v0 : 0<v) : κ≤δ/2 := by
  have b := PinFill.base0 (A:=A) v0 (by grind : 0≤M+δ/2)
  grind only

include κ0 gap shallow in
theorem working_envelope (s : Option (Fin v)) :
    (Q.cutLaw I.positive δ0 δ1 M1 s).Envelope κ (M+δ/2) := by
  have m0 : 0≤M+δ/2 := by grind
  have cap := B.exceptional_partner_count s
  have u := PinFill.base_le I.positive m0 cap
  have kb := path_gap_implies gap M1 I.positive
  have range (y : Fin v) (good : B.allowed s y=true) :
      δ/2≤(Q.law s).first y ∧ (Q.law s).first y≤2-δ/2 ∧
      δ/2≤(Q.law s).second y ∧ (Q.law s).second y≤2-δ/2 := by
    have m := B.marginals s y good
    have h := Q.second_stable s shallow y good
    have left : (Q.law s).first=(B.law s).first := by
      rw [Q.exactLaw];rfl
    rw [left]
    exact ⟨by grind,by grind,h⟩
  unfold cutLaw
  split
  next all =>
    constructor
    · intro y
      change κ≤(Q.law s).first y ∧ (Q.law s).first y≤2-κ
      have r := range y (all y)
      grind only
    · intro y
      change κ≤(Q.law s).second y ∧ (Q.law s).second y≤2-κ
      have r := range y (all y)
      grind only
    intro x y
    exact Rat.le_trans (Q.bounds s x y).2 (by grind)
  exact (Q.law s).filled_envelope (B.allowed s) I.positive δ0 δ1 m0 κ0 _
    (Q.bounds s) range (by grind)

include κ0 gap shallow in
theorem working_trials (s : Option (Fin v)) :
    TrialBounds (Q.cutLaw I.positive δ0 δ1 M1 s) (EdgeLaw.Envelope.rate v κ (M+δ/2)) :=
  (Q.working_envelope δ0 δ1 M1 κ0 gap shallow s).exact_trials I.positive M1 κ0
    (Rat.le_trans (path_gap_implies gap M1 I.positive) δ1)

def workingWriter (s : Option (Fin v)) : BulkWriter v (EdgeLaw.Envelope.rate v κ (M+δ/2)) :=
  ⟨Q.cutLaw I.positive δ0 δ1 M1 s,Q.working_trials δ0 δ1 M1 κ0 gap shallow s⟩

def workingWriters : List (BulkWriter v (EdgeLaw.Envelope.rate v κ (M+δ/2))) :=
  (none :: (List.finRange v).map some).map (Q.workingWriter δ0 δ1 M1 κ0 gap shallow)

theorem working_writers_size : (Q.workingWriters δ0 δ1 M1 κ0 gap shallow).length=v+1 := by
  simp only [workingWriters,List.length_map,List.length_cons,List.length_finRange]

theorem working_writer_mem (s : Option (Fin v)) {Jᵥ : EdgeLaw v}
    (same : Jᵥ=Q.cutLaw I.positive δ0 δ1 M1 s)
    (trials : TrialBounds Jᵥ (EdgeLaw.Envelope.rate v κ (M+δ/2))) :
    (⟨Jᵥ,trials⟩ : BulkWriter v _)∈Q.workingWriters δ0 δ1 M1 κ0 gap shallow := by
  subst Jᵥ
  apply List.mem_map.mpr
  refine ⟨s,?_,rfl⟩
  cases s with
  | none => exact List.mem_cons_self
  | some z => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z,List.mem_finRange _,rfl⟩)

noncomputable def workingSeatPlan {K : Nat} {F : Family g} {D U : AtomDecomposition F K} (R : D.Expansion)
    (X : U.Scaffold v) : SeatPlan R v where
  p := EdgeLaw.Envelope.rate v κ (M+δ/2)
  law t := Q.cutLaw I.positive δ0 δ1 M1 (R.pinType X t)
  trials t := Q.working_trials δ0 δ1 M1 κ0 gap shallow (R.pinType X t)

end BHPT.AtomPrep.PinMerge.PathJointBook
