module
public import BHPT.SmallCoreLargeOutsideStartup
public import BHPT.SmallCoreActualSidePrices

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted DiffuseOwner.SampleSchedule.Plan
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n p : Nat}
  {β : Rat} {qual : Fin (m+1)→Bool}
  (Z : Layout G F D n Paper.R Paper.δ β p qual)
variable {C : List (Fin (m+1+p))} {S₀ E : List (Edge (m+1+p))}

/-- Select the actual early large auxiliary tape from the named input
and one common pending-tips threshold. The sole original menu fixes
the roster and all assisted eligible source sets. -/
theorem native_large_with_actual_rates (S : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive C S₀)
    (largest : S.Largest) (run : Z.EarlyRun Z.hostGraph Z.internalDebits E) (bill : E.Perm S₀)
    (clear : ∀ e∈Z.internalDebits++E,¬onPanel (C++Z.exceptionPassive) e)
    (sc : Scale n Paper.R Paper.δ) (ok : Accepted G n Paper.R (kept F m D))
    (thin : 40*BlockClass.theta Paper.R≤β)
    (passiveSmall : (p:Rat)≤BlockClass.theta Paper.R*(n:Rat)) (shape : p<8*C.length)
    {k τ : Nat} (τpos : 0<τ) (half : 2*(p+Z.roster.debris.length)≤k)
    (capacity : Z.exceptionActive.length*k≤τ*(Z.restLabels.length/100))
    (sizes : ∀ x∈Z.exceptionActive,(Z.exceptionalFamily x).size≤k) :
    ∃ A : Z.NativeAuxTape,
      A.U=C ∧ A.peelPaid=S₀ ∧ HEq A.peel S ∧ A.peel.Largest ∧ A.DonorStock Z ∧
      A.DonorBound Z ∧ A.peelPaid⊆A.pre.payment ∧
      ∃ B : Z.AuxPrefixBook A.M A.pre A.peelPaid,
        (∀ y,forestLoad B.tips y≤τ+k/2) ∧ mass B.tips Prod.snd≤A.M.assisted.length*k ∧
        (∀ y∈Z.restLabels,(targetsInto (Z.internalDebits++A.last) A.U y).length≤A.U.length/10000000000+1) ∧
        LargeStock.AssistedDebt B.donors A.U.length p A.M.assisted.length ∧
        DegreeForecast B.degrees Z.restLabels.length (coreBudget n Paper.R) A.M.assisted.length := by
  have nd := (List.nodup_append.mp (List.nodup_append.mp Z.exception_separate).1).1
  have left : C.length≤Z.exceptionActive.length := (nd.sublist S.remain_sublist_native).length_le_of_subset S.remain
  have q : C.length+Z.exceptionPassive.length≤k/2 := by
    have a := Z.actual_roster_length S
    have b : Z.exceptionPassive.length=p := by simp [exceptionPassive]
    rw [b]
    omega
  let L : Z.LargeAssistLeafPlan C :=
    ⟨τ,k/2,k,τpos,Nat.le_trans (Nat.mul_le_mul_right _ left) capacity,(fun x h => sizes x (S.remain h)),
      q,Nat.le_of_lt shape⟩
  obtain ⟨A,s,t,heq,hmax,fresh,degree,included,B,prices⟩ :=
    Z.native_aux_tape_ready_with_book S largest run bill clear (some L) sc ok
      (by decide +kernel) thin passiveSmall
  obtain ⟨loads,weight,outside,donors,degrees⟩ := prices L rfl
  refine ⟨A,s,t,heq,hmax,fresh,degree,included,B,loads,weight,?_,donors,degrees⟩
  intro y yw
  rw [Z.native_aux_actual_contacts A fresh y yw]
  exact outside y yw

end BHPT.SmallCore.Regular.Layout
