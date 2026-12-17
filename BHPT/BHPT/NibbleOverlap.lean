module
public import BHPT.NibbleCalibration
public import BHPT.BinaryCounts
public import BHPT.CoinTests

@[expose] public section

namespace BHPT.Nibble

open Binary
variable {α β : Type}

def incidences (U : List α) (I : α→β→Bool) (e : β) :=
  count U (fun u => I u e)

def jointAvoid (U : List α) (E : List β) (I : α→β→Bool) (p : β→Rat) : Rat :=
  (E.map (fun e => if 0 < incidences U I e then 1-p e else 1)).prod

def separateAvoid (U : List α) (E : List β) (I : α→β→Bool) (p : β→Rat) : Rat :=
  (U.map (fun u => (E.map fun e => if I u e then 1-p e else 1).prod)).prod

theorem prod_map_mul (L : List α) (f g : α→Rat) :
    (L.map fun z => f z*g z).prod=(L.map f).prod*(L.map g).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.prod_cons,ih]
    grind

theorem prod_map_swap (U : List α) (E : List β) (f : α→β→Rat) :
    (U.map (fun u => (E.map fun e => f u e).prod)).prod =
      (E.map (fun e => (U.map fun u => f u e).prod)).prod := by
  induction U with
  | nil =>
    change 1=(E.map fun _ => (1:Rat)).prod
    exact (Coins.prod_map_one _ (fun _ _ => rfl)).symm
  | cons u U ih =>
    simp only [List.map_cons,List.prod_cons,ih,prod_map_mul]

theorem col_avoid (U : List α) (I : α→β→Bool) (p : β→Rat) (e : β) :
    (U.map (fun u => if I u e then 1-p e else 1)).prod = (1-p e)^(incidences U I e) := by
  induction U with
  | nil => simp [incidences,count]
  | cons x U ih =>
    have h : incidences (x::U) I e=(if I x e then 1 else 0)+incidences U I e := cons_count _ _ _
    rw [List.map_cons,List.prod_cons,ih,h]
    cases I x e
    · simp
    · change (1-p e)*(1-p e)^(incidences U I e)=(1-p e)^(1+incidences U I e)
      rw [Nat.add_comm 1,Rat.pow_succ,Rat.mul_comm]

theorem separate_eq (U : List α) (E : List β) (I : α→β→Bool) (p : β→Rat) :
    separateAvoid U E I p =
      jointAvoid U E I p * (E.map fun e => (1-p e)^(incidences U I e-1)).prod := by
  unfold separateAvoid jointAvoid
  rw [prod_map_swap,← prod_map_mul]
  apply congrArg List.prod
  apply List.map_congr_left
  intro e _
  rw [col_avoid]
  cases incidences U I e
  · simp
  · simp [Rat.pow_succ,Rat.mul_comm]

theorem avoid_power_bounds (p : Rat) (hp : 0≤p ∧ p≤1) (n : Nat) :
    0≤(1-p)^n ∧ 1-(n:Rat)*p≤(1-p)^n ∧ (1-p)^n≤1 := by
  induction n with
  | zero =>
    simp only [Rat.pow_zero,Rat.natCast_ofNat,Rat.zero_mul]
    exact ⟨by decide,by grind,Rat.le_refl⟩
  | succ n ih =>
    have t0 : 0≤1-p := by grind
    have u := Rat.mul_le_mul_of_nonneg_right ih.2.1 t0
    have e : 0≤(n:Rat)*p*p := Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hp.1) hp.1
    have v' := Rat.mul_le_mul_of_nonneg_right ih.2.2 t0
    rw [Rat.pow_succ,Rat.natCast_add]
    exact ⟨Rat.mul_nonneg ih.1 t0,by grind,by grind⟩

/-- The error from counting local survival independently is bounded by
the charge for every repeated mark address. This is an additive bound with
no division by a potentially vanishing survival factor. -/
theorem overlap_bound (U : List α) (E : List β) (I : α→β→Bool) (p : β→Rat)
    (positive : ∀ e∈E, 0≤p e ∧ p e≤1) :
    0≤jointAvoid U E I p - separateAvoid U E I p ∧
    jointAvoid U E I p - separateAvoid U E I p ≤
      (E.map fun e => ((incidences U I e-1:Nat):Rat)*p e).sum := by
  let A := jointAvoid U E I p
  let B := (E.map fun e => (1-p e)^(incidences U I e-1)).prod
  let cost := (E.map fun e => ((incidences U I e-1:Nat):Rat)*p e).sum
  have J0 (E : List β) (hp : ∀ e∈E, 0≤p e ∧ p e≤1) : 0≤jointAvoid U E I p ∧ jointAvoid U E I p≤1 := by
    induction E with
    | nil => change 0≤(1:Rat) ∧ 1≤1; exact ⟨by decide,Rat.le_refl⟩
    | cons e E ih =>
      have h := hp e (by simp)
      obtain ⟨lo,hi⟩ := ih (fun f hf => hp f (by simp [hf]))
      let f := if 0<incidences U I e then 1-p e else 1
      have g : 0≤f ∧ f≤1 := by
        unfold f
        split <;> exact ⟨by grind,by grind⟩
      have hi' := Rat.mul_le_mul_of_nonneg_left hi g.1
      change 0≤f*jointAvoid U E I p ∧ f*jointAvoid U E I p≤1
      exact ⟨Rat.mul_nonneg g.1 lo,by grind⟩
  have j := J0 E positive
  let loss e := 1-(1-p e)^(incidences U I e-1)
  have unit e (he : e∈E) : 0≤loss e ∧ loss e≤1 := by
    have h := avoid_power_bounds (p e) (positive e he) (incidences U I e-1)
    dsimp [loss]
    grind
  have loss_le e (he : e∈E) : loss e≤((incidences U I e-1:Nat):Rat)*p e := by
    have h := avoid_power_bounds (p e) (positive e he) (incidences U I e-1)
    dsimp [loss]
    grind
  have e' : (E.map fun e => 1-loss e).prod=B := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro e _
    dsimp [loss]
    grind
  have main := avoid_bounds E loss unit
  rw [e'] at main
  have paid : (E.map loss).sum≤cost :=
    Coins.rat_sum_map_le E loss _ loss_le
  have d0 : 0≤1-B := by grind
  have part : A*(1-B)≤1*(1-B) := Rat.mul_le_mul_of_nonneg_right j.2 d0
  have report := Rat.mul_nonneg j.1 d0
  rw [separate_eq]
  change 0≤A-A*B ∧ A-A*B≤cost
  exact ⟨by grind,by grind⟩

end BHPT.Nibble
