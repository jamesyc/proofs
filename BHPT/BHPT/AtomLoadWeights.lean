module
public import BHPT.AtomLoadLaws

@[expose] public section

namespace BHPT.AtomPrep

open Binary Coins Nibble
variable {v : Nat} {ι : Type}

def weightedDemand (L : List ι) (w : ι→Rat) (D : ι→Rat) : Rat :=
  (L.map (fun x => w x*D x)).sum

theorem weightedDemand_nonneg (L : List ι) (w D : ι→Rat)
    (w0 : ∀ a∈L,0≤w a) (d0 : ∀ a∈L,0≤D a) :
    0≤weightedDemand L w D :=
  sum_nonneg L _ (fun a ha => Rat.mul_nonneg (w0 a ha) (d0 a ha))

theorem weightedDemand_upper (L : List ι) (w D : ι→Rat) (b : Rat)
    (w0 : ∀ a∈L,0≤w a) (cap : ∀ a∈L,D a≤b) :
    weightedDemand L w D≤b*(L.map w).sum := by
  rw [←rat_sum_map_scale]
  apply rat_sum_map_le
  intro a ha
  rw [Rat.mul_comm b (w a)]
  exact Rat.mul_le_mul_of_nonneg_left (cap a ha) (w0 a ha)

/-- Jointly budget occupied pin slots and desired leaf slots.
Separate per-guest estimates would not prove the denominator or the
strict slack in Joint-pins (1). The weight is normalized by host order. -/
theorem combined_slot_slack (Pin Tip : List ι) (w O L : ι→Rat)
    (α : Rat) (α0 : 0<α) (α2 : α≤2)
    (wp : ∀ a∈Pin,0≤w a) (wt : ∀ a∈Tip,0≤w a)
    (hp : ∀ a∈Pin,0≤O a ∧ O a≤2-α) (ht : ∀ a∈Tip,0≤L a ∧ L a≤2-α)
    (half : 2*((Pin.map w).sum+(Tip.map w).sum)≤1) :
    let G := 1-weightedDemand Pin w O
    α/2≤G ∧ weightedDemand Tip w L/G≤1-α/2 := by
  let A := weightedDemand Pin w O
  let B := weightedDemand Tip w L
  change α/2≤1-A ∧ B/(1-A)≤1-α/2
  have Ap : 0≤A := weightedDemand_nonneg Pin w O wp (fun a ha => (hp a ha).1)
  have Bp : 0≤B := weightedDemand_nonneg Tip w L wt (fun a ha => (ht a ha).1)
  have g : A+B≤1-α/2 := by
    have sum := Coins.rat_add_le
      (weightedDemand_upper Pin w O (2-α) wp (fun a ha => (hp a ha).2))
      (weightedDemand_upper Tip w L (2-α) wt (fun a ha => (ht a ha).2))
    change A+B≤_ at sum
    have c := Rat.mul_le_mul_of_nonneg_left half (by grind : 0≤(2-α)/2)
    have mc := Rat.mul_inv_cancel (2:Rat) (by decide)
    simp only [Rat.div_def] at c ⊢
    grind
  have l : α/2≤1-A := by grind
  refine ⟨l,?_⟩
  have αh : 0<α/2 := Rat.mul_pos α0 (Rat.inv_pos.mpr (by decide))
  have G0 : 0<1-A := by grind
  apply Rat.le_of_mul_le_mul_right _ G0
  rw [Rat.div_mul_cancel (Rat.ne_of_gt G0)]
  have c := Rat.mul_nonneg (Rat.le_of_lt αh) Ap
  grind

def mixedJoint (G : List ι) (w : ι→Rat) (J : ι→EdgeLaw v) (e : Directed v) : Rat :=
  weightedDemand G w (fun g => (J g).joint e)

theorem mixed_joint_row (G : List ι) (w : ι→Rat) (J : ι→EdgeLaw v) (y : Fin v) :
    ((List.finRange v).map (fun z => mixedJoint G w J (y,z))).sum=
      (v:Rat)*weightedDemand G w (fun g => (J g).first y) := by
  unfold mixedJoint weightedDemand
  rw [rat_sum_map_swap]
  have e g : ((List.finRange v).map (fun z => w g*(J g).joint (y,z))).sum=
      (v:Rat)*(w g*(J g).first y) := by
    rw [rat_sum_map_scale,(J g).row_sum]
    grind
  rw [List.map_congr_left (fun g _ => e g),rat_sum_map_scale]

theorem mixed_joint_symm (G : List ι) (w : ι→Rat) (J : ι→EdgeLaw v) (r : Rat)
    (y z : Fin v) (common : ∀ a∈G,(J a).joint (y,z)+(J a).joint (z,y)=r) :
    mixedJoint G w J (y,z)+mixedJoint G w J (z,y)=(G.map w).sum*r := by
  unfold mixedJoint weightedDemand
  rw [←rat_sum_map_add]
  have e a (ha : a∈G) : w a*(J a).joint (y,z)+w a*(J a).joint (z,y)=r*w a := by
    rw [←Rat.mul_add,common a ha,Rat.mul_comm]
  rw [List.map_congr_left e,rat_sum_map_scale,Rat.mul_comm]

end BHPT.AtomPrep
