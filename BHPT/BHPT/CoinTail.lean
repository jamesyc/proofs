module
public import BHPT.CoinOutcomes

@[expose] public section

namespace BHPT.Coins

open Martingale RatBounds
variable {α : Type} [DecidableEq α]

private theorem pow_add_rat {q : Rat} (h : q≠0) (u r : Nat) :
    q^(u+r)=q^u*q^r := by
  rw [← Rat.zpow_natCast,Int.natCast_add,Rat.zpow_add h,Rat.zpow_natCast,Rat.zpow_natCast]

private theorem pow_mul_rat {q : Rat} (h : q≠0) (u r : Nat) :
    q^(u*r)=(q^u)^r := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.mul_succ,pow_add_rat h,ih,Rat.pow_succ]

private theorem pow_base {a b : Rat} (ha : 0≤a) (hh : a≤b) (n : Nat) :
    a^n≤b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih ha)
      (Rat.mul_le_mul_of_nonneg_left hh (Rat.pow_nonneg (Rat.le_trans ha hh)))

private theorem cut_nat {x : Rat} {k : Nat}
    (cleared : ((cut k x:Int):Rat)=(k:Rat)*x) (nonneg : 0≤x) :
    ((cut k x).toNat:Rat)=(k:Rat)*x := by
  have h : 0≤(cut k x:Rat) := by rw [cleared]; exact Rat.mul_nonneg Rat.natCast_nonneg nonneg
  have h' : 0≤cut k x := Rat.intCast_nonneg.mp h
  have e : ((cut k x).toNat:Int)=cut k x := Int.toNat_of_nonneg h'
  rw [← Rat.intCast_natCast,e,cleared]

/-- An elementary bounded-differences inequality for any finite independent
rational Bernoulli experiment. The freely chosen integer moment order gives
a polynomially small tail at a polynomially growing standardized deviation.
All conditional estimates and simultaneous-use hypotheses are explicit. -/
theorem bernoulli_differences (p : α→Rat) (L : List α) (nd : L.Nodup)
    (f : (α→Bool)→Rat) (d : α→Rat)
    (law : ∀ a∈L, 0≤p a ∧ p a≤1)
    (width : ∀ a∈L, HasWidth f a (d a))
    (scale δ : Rat) (lam : 0≤scale) (delta : 0≤δ) (r : Nat) (rPos : 0<r)
    (step : ∀ a∈L, scale*d a≤1/2)
    (squares : (L.map fun a => 2*(scale*d a)*(scale*d a)*p a).sum≤1/2) :
    (1+scale*(δ/(r:Rat)))^r *
      expectation p L (fun ω => indicator (decide (δ≤f ω-expectation p L f))) ≤ 2 := by
  let a := δ/(r:Rat)
  let μ := expectation p L f
  have r0 : 0<(r:Rat) := Rat.natCast_pos.mpr rPos
  have a0 : 0≤a := by
    have h : 0≤(r:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr r0)
    exact Rat.mul_nonneg delta h
  have ar : a*(r:Rat)=δ := Rat.div_mul_cancel (Rat.ne_of_gt r0)
  obtain ⟨k,kpos,clear⟩ := finite_clear (δ::a::(allMeans p L f++L.map d))
  have k0 : 0<(k:Rat) := Rat.natCast_pos.mpr kpos
  let s := scale/(k:Rat)
  have s0 : 0≤s := Rat.mul_nonneg lam (Rat.le_of_lt (Rat.inv_pos.mpr k0))
  have sk : s*(k:Rat)=scale := Rat.div_mul_cancel (Rat.ne_of_gt k0)
  have clearMeans : Cleared (allMeans p L f) k := fun x hx =>
    clear x (List.mem_cons_of_mem δ (List.mem_cons_of_mem a (List.mem_append_left _ hx)))
  have clr d0 (hd : d0∈L.map d) : ((cut k d0:Int):Rat)=(k:Rat)*d0 :=
    clear d0 (List.mem_cons_of_mem δ (List.mem_cons_of_mem a (List.mem_append_right _ hd)))
  have muClear : ((cut k μ:Int):Rat)=(k:Rat)*μ :=
    clearMeans μ (mean_in_means p L f)
  have deltaClear : ((cut k δ:Int):Rat)=(k:Rat)*δ := clear δ (by simp)
  have aClear : ((cut k a:Int):Rat)=(k:Rat)*a := clear a (by simp)
  let cn x := (cut k (d x)).toNat
  have cnExact x (hx : x∈L) : (cn x:Rat)=(k:Rat)*d x := by
    have hw := width x hx (fun _ => false)
    have dp : 0≤d x := by grind
    exact cut_nat (clr (d x) (List.mem_map.mpr ⟨x,hx,rfl⟩)) dp
  have cBound x (hx : x∈L) : (k:Rat)*d x≤(cn x:Rat) := by rw [cnExact x hx]; exact Rat.le_refl
  have cScale x (hx : x∈L) : (cn x:Rat)*s = scale*d x := by
    rw [cnExact x hx]
    grind
  let allowance (x : α) := (cn x,p x*((cn x:Rat)*(cn x:Rat)))
  have hT := reveal_variance p L nd f d cn k law width cBound clearMeans
  have incSmall : ∀ c∈L.map allowance, (c.1:Rat)*s≤1/2 := by
    intro c hc
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
    change (cn x:Rat)*s≤1/2
    rw [cScale x hx]
    exact step x hx
  have varSmall : paidVariance s (L.map allowance)≤1/2 := by
    unfold paidVariance
    rw [List.map_map]
    have e : L.map ((fun v => varianceCap s v.2) ∘ allowance) =
        L.map (fun a => 2*(scale*d a)*(scale*d a)*p a) := by
      apply List.map_congr_left
      intro x hx
      change 2*s*s*(p x*((cn x:Rat)*(cn x:Rat)))=_
      have hx' := cScale x hx
      grind
    rwa [e]
  have tail := tail_of_small_variance hT s s0 incSmall varSmall (cut k δ)
  rw [reveal_mean] at tail
  have same : expectation p L (fun ω => indicator
      (decide (cut k δ≤cut k (f ω)-cut k μ))) =
      expectation p L (fun ω => indicator (decide (δ≤f ω-μ))) := by
    apply agrees_on_outcomes
    intro ω hω
    have h : ((cut k (f ω):Int):Rat)=(k:Rat)*f ω := clearMeans (f ω) (value_in_means p L f hω)
    have equiv : (cut k δ≤cut k (f ω)-cut k μ) ↔ δ≤f ω-μ := by
      rw [← Rat.intCast_le_intCast,Rat.intCast_sub,deltaClear,h,muClear]
      have e : (k:Rat)*f ω-(k:Rat)*μ=(k:Rat)*(f ω-μ) := by grind
      rw [e]
      exact ⟨fun k => Rat.le_of_mul_le_mul_left k k0,
        fun d => Rat.mul_le_mul_of_nonneg_left d (Rat.le_of_lt k0)⟩
    have e : decide (cut k δ≤cut k (f ω)-cut k μ) = decide (δ≤f ω-μ) :=
      Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact equiv)
    rw [e]
  change (1+s)^cut k δ*expectation p L (fun ω => indicator
    (decide (cut k δ≤cut k (f ω)-cut k μ))) ≤ 2 at tail
  rw [same] at tail
  let j := (cut k a).toNat
  have jc : (j:Rat)=(k:Rat)*a := cut_nat aClear a0
  have je : cut k δ=((j*r:Nat):Int) := by
    apply Rat.intCast_inj.mp
    rw [deltaClear,Rat.intCast_natCast,Rat.natCast_mul,jc]
    grind
  have js : (j:Rat)*s=scale*a := by rw [jc]; grind
  have q0 : 0<1+s := by grind
  have bern := power_lower j s0
  rw [js] at bern
  have ben : 0≤(1+scale*a) := by
    have h := Rat.mul_nonneg lam a0
    grind
  have grow := pow_base ben bern r
  rw [je,Rat.zpow_natCast,pow_mul_rat (Rat.ne_of_gt q0)] at tail
  have pr := exp_indicator_nonneg p L law (fun ω => decide (δ≤f ω-μ))
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right grow pr) tail

/-- The unweighted bounded differences bound is a corollary, using
only that every Bernoulli probability is at most one. -/
theorem bounded_differences (p : α→Rat) (L : List α) (nd : L.Nodup)
    (f : (α→Bool)→Rat) (d : α→Rat)
    (law : ∀ a∈L, 0≤p a ∧ p a≤1)
    (width : ∀ a∈L, HasWidth f a (d a))
    (scale δ : Rat) (lam : 0≤scale) (delta : 0≤δ) (r : Nat) (rPos : 0<r)
    (step : ∀ a∈L, scale*d a≤1/2)
    (squares : (L.map fun a => 2*(scale*d a)*(scale*d a)).sum≤1/2) :
    (1+scale*(δ/(r:Rat)))^r *
      expectation p L (fun ω => indicator (decide (δ≤f ω-expectation p L f))) ≤ 2 := by
  apply bernoulli_differences p L nd f d law width scale δ lam delta r rPos step
  have sum_le (M : List α) (sub : M ⊆ L) :
      (M.map fun a => 2*(scale*d a)*(scale*d a)*p a).sum≤
        (M.map fun a => 2*(scale*d a)*(scale*d a)).sum := by
    induction M with
    | nil => exact Rat.le_refl
    | cons x M ih =>
      have h := width x (sub (List.mem_cons_self ..)) (fun _ => false)
      have d0 : 0≤d x := by grind
      have d0' := Rat.mul_nonneg lam d0
      have nn := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) d0') d0'
      have a := Rat.mul_le_mul_of_nonneg_left (law x (sub (List.mem_cons_self ..))).2 nn
      rw [Rat.mul_one] at a
      exact rat_add_le a (ih (fun e he => sub (List.mem_cons_of_mem x he)))
  exact Rat.le_trans (sum_le L (fun {_} h => h)) squares

end BHPT.Coins
