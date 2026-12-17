module
public import BHPT.PathCaseAPrimaryIdeal

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun BulkSnapshot PinColor Decomp
variable {v g K n w A c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    (X : U.Scaffold v) (R : D.Expansion) (z : Fin v)
    {L : Fin g→Nat} (cost : D.Costed w v L)
def sourceDebtAt (v g w b : Nat) (F₀ M : Rat) : Rat :=
  (g:Rat)*(F₀*(v:Rat)/(w:Rat))+(b:Rat)*(v:Rat)*(F₀+M)

variable (B : BulkBoard R v c) {δ M : Rat} {V : LoadProfile v}
  (J : RosterJointBook X.hub n A δ M V) (I : PathCase.PTilt.Input v)
  (Q : PathJointBook J I) (F₀ : Rat)
  (δ0 : 0<δ/2) (δ1 : δ/2≤1) (M1 : 1≤M+δ/2)
  (laws : ∀ a,(B.cell a).source=Q.cutLaw I.positive δ0 δ1 M1 (R.pinType X a))
  (bound : ∀ a,(B.cell a).source.first z≤F₀)
  (regular : J.RegularSources)
  (sk : ∀ i,(D i).skeleton=(U i).skeleton)
  (old : ∀ i,(D i).old=(U i).old)
  (disj : ∀ i x,x∈(D i).newOrder→x∉(D i).old)

include cost laws regular sk old disj in
theorem path_source_ideal_upper_capped (w0 : 0<w) (F0 : 0≤F₀) (M0 : 0≤M)
    (fit : ∀ i,(F i).order≤v) (half : ∀ a,(B.cell a).source.first z≤F₀) :
    B.sourcePlan (fun _=>1) z ≤ R.rawPrimary ((J.law none).first z)+
      X.primaryHubGoal R J.pin.O z + sourceDebtAt v g w J.badGuests.length F₀ M := by
  classical
  have main := rat_sum_map_le (List.finRange D.jobs.length) _ _
    (fun a _=>X.path_source_job_cover R z cost B J I Q F₀ δ0 δ1 M1 laws half regular sk old disj F0 M0 a)
  rw [rat_sum_map_add,rat_sum_map_add,rat_sum_map_add] at main
  have spare0 := R.primary_outstanding z cost w0
  have spare := Rat.mul_le_mul_of_nonneg_left spare0
    (Rat.mul_nonneg F0 (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<2))))
  have es : (F₀/2)*((List.finRange D.jobs.length).map fun a=>
      if R.ExceptionalPrimary a then (2:Rat) else 0).sum=
    ((List.finRange D.jobs.length).map fun a=>if R.ExceptionalPrimary a then F₀ else 0).sum := by
    rw [←rat_sum_map_scale]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    split
    · exact Rat.div_mul_cancel (by decide)
    · exact Rat.mul_zero _
  simp only [Rat.div_def] at es spare
  rw [es] at spare
  have ex : (F₀/2)*((g:Rat)*(2*(v:Rat)/(w:Rat)))=(g:Rat)*(F₀*(v:Rat)/(w:Rat)) := by
    simp only [Rat.div_def]
    have eq := Rat.inv_mul_cancel (2:Rat) (by decide)
    grind only
  simp only [Rat.div_def] at ex
  rw [ex] at spare
  have bad := bad_job_mass cost J.badGuests (F₀+M) (by grind) fit
  have eq : B.sourcePlan (fun _=>1) z=((List.finRange D.jobs.length).map fun a=>
      if 0<(D.job a).2.fixed.length then (B.cell a).source.first z else 0).sum := by
    unfold BulkBoard.sourcePlan
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    rw [Rat.mul_one]
    rfl
  rw [eq,R.raw_ledger_original cost _ disj,X.primary_hub_ledger R z,sourceDebtAt]
  grind only

end BHPT.AtomPrep.AtomDecomposition.Scaffold
