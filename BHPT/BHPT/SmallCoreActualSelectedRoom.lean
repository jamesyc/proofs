module
public import BHPT.SmallCoreAssistedChronologyStep

@[expose] public section

namespace BHPT.SmallCore.Assisted
variable {w : Nat}

/-- Numerical room on the actual many-label branch. The fixed-part
coordinate prices use only earlier neighbors, even when its source
contains arbitrarily many historical auxiliary sites. -/
theorem actual_selected_visible_room (Q W wBan : List (Fin w))
    (size core oc fixed cLoss dLoss fLoss : Nat)
    (qlen : Q.length=size) (depth : 1000≤size)
    (bank : 10000*size≤W.length) (coreFit : 1000*core≤W.length)
    (injectFit : 100*(oc+fixed)≤size)
    (donorFit : 5*wBan.length≤W.length)
    (centerLoss : 10000*cLoss≤size) (donorLoss : 4*dLoss≤W.length)
    (auxLoss : fLoss≤size/10^40)
    (apart : ∀ y∈W,y∉Q) (qn : Q.Nodup) (wn : W.Nodup) :
    VisibleRoom Q W [] wBan (333*size/1000) oc core fixed cLoss dLoss fLoss (10^30+3) := by
  refine ⟨?_,?_,apart,qn,wn⟩
  · simp only [List.length_nil,Nat.add_zero,qlen]
    omega
  · have chem : (10^30+3)*fLoss≤size := by
      have a := Nat.mul_le_mul_right fLoss (by decide +kernel : 10^30+3≤10^40)
      have b : 10^40*fLoss≤size := by
        rw [Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le (by decide +kernel)).mp auxLoss
      exact Nat.le_trans a b
    omega

end BHPT.SmallCore.Assisted
