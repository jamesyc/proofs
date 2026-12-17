module
public import BHPT.SmallCoreHeavyFront
public import BHPT.SmallCoreHeavyReadMass

@[expose] public section
namespace BHPT.SmallCore.Heavy
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure
open DiffuseOwner DiffuseOwner.SampleSchedule DiffuseOwner.SampleSchedule.Plan Weighted.Hybrid.TinyTape
variable {F : Family b} {T R : Nat} {A : Source F T R}
open SampleFactorial
namespace Phases
variable (P : Phases A)

def Expanded (xs : List (Fin b)) : Prop :=
  ∀ (I Y : List (Fin b)),I.Nodup→Y.Nodup→I.length=Y.length→I.length≤b/2→
    (1:Rat)/5*expansionMass (precision R)*(I.length:Rat)≤
      (originalHits ((P.stream true).map Task.read) xs I (complementary Y)).sum

theorem expanding_front (lower : ∀ i,sampleAlpha*exactMean F≤A.goodMass i (P.front i)) :
    ∃ xs X, Trace A.layout .directed A.start (P.stream true) xs X ∧ A.Caps X.usage ∧
      (∀ x,(X.usage 3 x:Rat)≤(11:Rat)/1000*exactMean F) ∧ P.Expanded xs := by
  have onepool (j : Fin 1) (L : List (Fin b)) : A.layout.inPool j L = L := by
    apply List.filter_eq_self.mpr
    intro x _
    exact decide_eq_true (Fin.ext (by have y : j=0 := Fin.ext (by omega);rw [y];rfl))
  have count (j : Fin 1) : A.layout.poolSize j = b := by
    rw [PoolLayout.poolSize,onepool,List.length_finRange]
  have mass_eq (i : Fin b) (j : Fin 1) :
      siteMass ((P.stream true).map Task.read) i j=guestMass ((P.stream true).map Task.read) i := by
    apply rowMass_congr
    intro s _
    have e : s.pool=j := Fin.ext (by omega)
    simp only [e,and_true]
  have limit := sample_denom_true 1 (by decide) b
  obtain ⟨ab,bnd⟩ := P.front_range lower
  have guest (i : Fin b) :
      expansionMass (precision R) ≤ guestMass ((P.stream true).map Task.read) i ∧
      guestMass ((P.stream true).map Task.read) i≤(101:Rat)/100*expansionMass (precision R) := by
    have e:=bnd i
    grind
  have minor (j : Fin 1) : (b:Rat)≤23000*(A.layout.minDenom j:Rat) := by
    change (b:Rat)≤23000*(sampleDenom 1 b:Rat)
    have z : (0:Rat)≤(b:Rat) := Rat.natCast_nonneg
    grind
  have major (j : Fin 1) : (99:Rat)/100*1*(A.layout.poolSize j:Rat)≤(A.layout.minDenom j:Rat) := by
    rw [count];exact limit
  have cell (i : Fin b) (j : Fin 1) :
      siteMass ((P.stream true).map Task.read) i j ≤
      (1001:Rat)/1000*expansionMass (precision R)*(A.layout.poolSize j:Rat)/(b:Rat) := by
    rw [mass_eq,count,Rat.mul_div_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr A.b0))]
    exact (bnd i).2
  have rect (I Y : List (Fin b)) (_ : I.Nodup) (_ : Y.Nodup) (j : Fin 1) :
      rowMass I (fun i => hitCountIn A.layout i j Y)≤
        1*(I.length:Rat)*((A.layout.inPool j Y).length:Rat)+0*(A.layout.poolSize j:Rat)*(A.layout.poolSize j:Rat) := by
    rw [onepool,Rat.zero_mul,Rat.zero_mul,Rat.add_zero,Rat.one_mul,Rat.mul_comm,←rowMass_const]
    exact rowMass_le _ _ _ (fun i _ => (hitCount_cap _ _ _ _).2)
  obtain ⟨xs,X,tr,ok,_,_,ex⟩ := exact_expanding_run A.layout .directed P.FrontOK
    P.front_ready P.front_preserve A.start (P.stream true) P.front_initial A.paid A.unique
    (expansionMass (precision R)) 1 0 ab (by decide) (by decide) (by decide +kernel)
    A.b0 guest minor major cell rect
  obtain ⟨_,_,_,_,caps,cost⟩ := ok
  exact ⟨xs,X,tr,caps,cost,ex⟩

end Phases
end BHPT.SmallCore.Heavy
