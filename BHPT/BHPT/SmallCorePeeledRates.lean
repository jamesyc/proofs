module
public import BHPT.SmallCorePeeledMarch

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

/-- The peeled sequence uses one tenth of the native donor palette as
degree threshold and one hundredth as the total exceptional-mask
allowance. The input is a much weaker scale than the paper supplies. -/
theorem peel_rates_explicit (b k τ : Nat) (τpos : 0<τ) (widthPos : 0<width n R)
    (smallCore : b≤width n R)
    (bay : 10000*(Z.exceptionActive.length+width n R)≤Z.restLabels.length)
    (leafBudget : Z.exceptionActive.length*k≤τ*(Z.restLabels.length/100)) :
    ∃ P : Z.PeelRates,
      P.coreCap=b ∧ P.leafCap=k ∧ P.leafThreshold=τ ∧ P.degreeThreshold=Z.restLabels.length/10 ∧
      width n R≤P.degreeThreshold+(P.coreCap+1) ∧
      Z.restLabels.length*width n R+
        Z.exceptionActive.length*(2*(P.coreCap+1))≤P.degreeThreshold*P.degreeAllowance ∧
      Z.exceptionActive.length*P.leafCap≤P.leafThreshold*P.leafAllowance := by
  let w := Z.restLabels.length
  let s := Z.exceptionActive.length
  let v := width n R
  have ww : 10000*(s+v)≤w := bay
  have bp : b≤v := smallCore
  have vp : 0<v := widthPos
  have h : 10000≤w := by omega
  have room : 1+b+w/100+w/100+(w/10+(b+1))≤w := by omega
  let P : Z.PeelRates := ⟨b,k,w/10,τ,w/100,w/100,by omega,τpos,room⟩
  refine ⟨P,rfl,rfl,rfl,rfl,?_,?_,leafBudget⟩
  · change v≤w/10+(b+1)
    omega
  · change w*v+s*(2*(b+1))≤w/10*(w/100)
    have cap : 2*(b+1)≤2*w := by omega
    calc
      _ ≤ w*v+s*(2*w) := Nat.add_le_add_left (Nat.mul_le_mul_left _ cap) _
      _ = w*(v+2*s) := by
        rw [Nat.mul_add]
        congr 1
        ac_rfl
      _ ≤ (20*(w/10))*(v+2*s) := Nat.mul_le_mul_right _ (by omega)
      _ = w/10*(20*(v+2*s)) := by
        rw [Nat.mul_comm 20 (w/10),Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem peel_rates (b k τ : Nat) (τpos : 0<τ) (widthPos : 0<width n R)
    (smallCore : b≤width n R)
    (bay : 10000*(Z.exceptionActive.length+width n R)≤Z.restLabels.length)
    (leafBudget : Z.exceptionActive.length*k≤τ*(Z.restLabels.length/100)) :
    ∃ P : Z.PeelRates,
      P.coreCap=b ∧ P.leafCap=k ∧ P.leafThreshold=τ ∧
      width n R≤P.degreeThreshold+(P.coreCap+1) ∧
      Z.restLabels.length*width n R+
        Z.exceptionActive.length*(2*(P.coreCap+1))≤P.degreeThreshold*P.degreeAllowance ∧
      Z.exceptionActive.length*P.leafCap≤P.leafThreshold*P.leafAllowance := by
  obtain ⟨P,h,k,t,_,a,c,d⟩ := Z.peel_rates_explicit b k τ τpos widthPos smallCore bay leafBudget
  exact ⟨P,h,k,t,a,c,d⟩

end BHPT.SmallCore.Regular.Layout
