module
public import BHPT.PathChestTower

@[expose] public section

/-! Initial protection with explicit placement budget. The
unknown last core has at most 6*a*m sites. In particular a
single threshold works uniformly over every sampled tower. -/

namespace BHPT.PathCase.Engine
variable {b a m t j k : Nat} {E A R : ArcStock b}
  {M I O V : List (Fin b)} {p : Rat}

theorem reserve_mono {x y : Nat} (h : x ≤ y) : reserveCost x ≤ reserveCost y := by
  have u := Nat.mul_le_mul h h
  exact Nat.add_le_add (Nat.mul_le_mul_left _ u)
    (Nat.mul_le_mul_left _ (Nat.add_le_add u (Nat.mul_le_mul u u)))

def targetCost (a m : Nat) := reserveCost (3*(2*a*m))
def engineCut (a m t k : Nat) :=
  2*a*m + 2*k*(1+2*targetCost a m) + 2*a*(2*targetCost a m*t)

theorem target_bound (w : Tower E a m p (2*(t:Rat)⁻¹) I V) :
    reserveCost (sites V).length ≤ targetCost a m := by
  rw [site_size]
  exact reserve_mono (Nat.mul_le_mul_left _ (Nat.le_of_lt w.last.2.2.2))

theorem price_space {n i z : Nat} (grow : 4*k ≤ a) (kp : 0 < k)
    (s : a*i ≤ 2*n) (budget : 2*k*z ≤ n) : i+z ≤ n/k := by
  have w := Nat.mul_le_mul_right i grow
  apply (Nat.le_div_iff_mul_le kp).mpr
  rw [Nat.add_mul,Nat.mul_comm i,Nat.mul_comm z]
  rw [Nat.mul_assoc] at w budget
  omega

theorem first_room (ha : 4*k ≤ a) (kp : 0 < k) (big : engineCut a m t k ≤ M.length)
    (L : Layer E a m p (2*(t:Rat)⁻¹) M I O) (w : Tower E a m p (2*(t:Rat)⁻¹) I V) :
    I.length + 1 + 2*reserveCost (sites V).length ≤ M.length/k := by
  rw [Nat.add_assoc]
  apply price_space ha kp L.step.upper
  have v := target_bound w
  have b1 := Nat.mul_le_mul_left (2*k) (show 1+2*reserveCost (sites V).length ≤
    1+2*targetCost a m by omega)
  unfold engineCut at big
  omega

theorem first_cost (ha : 4 ≤ a) (big : engineCut a m t k ≤ M.length)
    (L : Layer E a m p (2*(t:Rat)⁻¹) M I O) (w : Tower E a m p (2*(t:Rat)⁻¹) I V) :
    2*reserveCost (sites V).length*t ≤ I.length ∧
    2*reserveCost (sites V).length*t ≤ O.length := by
  have c := Nat.mul_le_mul_right t (Nat.mul_le_mul_left 2 (target_bound w))
  have d : 2*a*(2*targetCost a m*t) ≤ M.length := Nat.le_trans (Nat.le_add_left ..) big
  have e := Nat.le_of_mul_le_mul_left (Nat.le_trans d L.step.ratio) (show 0 < 2*a by omega)
  have z := L.step.halves' ha
  have g := L.step.split
  omega

theorem count_sub {c : Role} {B : List (Site b)}
    (sub : R ⊆ E) (V : List (Fin b)) :
    hits R c B V ≤ hits E c B V := by
  apply List.countP_mono_left
  intro z _ h;apply List.all_eq_true.mpr
  intro x hx
  have a : linked R (c,z) x = true := List.all_eq_true.mp h x hx
  rw [linked,decide_eq_true_eq] at a ⊢
  exact a.imp (fun t => sub t) (fun t => sub t)

theorem Opening.annulus {core : List (Site b)} {ban : List (Fin b)}
    (q : Opening E core ban A R) (nd : V.Nodup)
    (base : Regular E M V p (2*(t:Rat)⁻¹)) (tp : 0 < t)
    (room : 2*reserveCost core.length*t ≤ V.length) :
    Regular R M V p (3*(t:Rat)⁻¹) := by
  have tp' := Rat.natCast_pos.mpr tp
  have sub : R ⊆ E := fun _ e => q.exact.mem_iff.mp (List.mem_append.mpr (.inr e))
  have charge : ((2*reserveCost core.length : Nat):Rat) ≤ (t:Rat)⁻¹ * V.length := by
    apply Rat.le_of_mul_le_mul_left _ tp'
    rw [←Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt tp'),Rat.one_mul,
      ←Rat.natCast_mul,Nat.mul_comm]
    exact Rat.natCast_le_natCast.mpr room
  intro c B h m
  have n := Rat.natCast_le_natCast.mpr (q.stable c B V nd)
  rw [Rat.natCast_add] at n
  have e : Near (hits R c B V) (hits E c B V) ((2*reserveCost core.length:Nat):Rat) :=
    ⟨Rat.le_trans (Rat.natCast_le_natCast.mpr (count_sub sub V))
      (by have u := Rat.natCast_nonneg (a:=2*reserveCost core.length);grind),n⟩
  have all := e.combine (base c B h m)
  exact all.grow (by grind)

end BHPT.PathCase.Engine
