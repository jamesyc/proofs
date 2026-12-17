module
public import BHPT.PinAssembledBank

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {l r v g : Nat}

theorem PinBank.forecast_nonneg (B : PinBank l r) (n : Nat) (T : Line l r→Bool) (keep : Port l r→Bool) :
    0≤B.forecast n T keep := by
  change 0≤((B.lines.filter T).map fun e => copyFrequency (2^n) (B.liveWeight keep e)).sum
  apply sum_nonneg
  intro e he
  exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt
    (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.pow_pos (by decide : 0<2)))))

theorem PinBank.forecast_cap (B : PinBank l r) (n : Nat) (T : Line l r→Bool) (keep : Port l r→Bool)
    (u : Port l r) (contained : ∀ e,T e=true→touch u e) : B.forecast n T keep≤1 := by
  change ((B.lines.filter T).map fun e => copyFrequency (2^n) (B.liveWeight keep e)).sum≤1
  rw [sum_filter_as_ite]
  apply Rat.le_trans _ (B.live_cap keep u)
  apply rat_sum_map_le
  intro e h
  cases f : T e
  · simp only [Bool.false_eq_true,ite_false]
    split
    · exact B.live_nonneg keep e h
    · exact Rat.le_refl
  · simp only [ite_true,ite_eq_left (contained e f)]
    exact (frequency_bounds (2^n) (Nat.pow_pos (by decide : 0<2)) _ (B.live_nonneg keep e h)).1

def PinBank.fiberFar (B : PinBank l r) (n d : Nat) (keep : Port l r→Bool)
    (T V : Line l r→Bool) (v g : Nat) : Prop :=
  let P := B.prepared n keep
  let lines : Fin P.colored.length→Line l r := fun i => P.colored[i.val].1
  ∃ Q : PinProjection lines v g,
    ∀ x∈markCopies lines T,∀ y∈markCopies lines V,
      ¬PairWithin Q.incidence (4*(n*(d+1))) (Q.token x).pair (Q.token y).pair

noncomputable def PinBank.conditionalMixed (B : PinBank l r) (n d : Nat) (s : Rat)
    (T V : Line l r→Bool) (keep : Port l r→Bool) : Rat :=
  let P := B.prepared n keep
  let lines : Fin P.colored.length→Line l r := fun i => P.colored[i.val].1
  expectation (planProb s) (planAddresses P.colored.length n)
    (fun w => groupStatus P.plan d (markCopies lines T) true w*
      groupStatus P.plan d (markCopies lines V) false w)

theorem PinBank.conditional_mixed_factor (B : PinBank l r) (n d : Nat) (s : Rat)
    (T V : Line l r→Bool) (keep : Port l r→Bool)
    (far : B.fiberFar n d keep T V v g) :
    B.conditionalMixed n d s T V keep=
      B.conditionalOccupancy n d s T keep*(1-B.conditionalOccupancy n d s V keep) := by
  let P := B.prepared n keep
  let lines : Fin P.colored.length→Line l r := fun i => P.colored[i.val].1
  obtain ⟨Q,far⟩ := far
  unfold PinBank.conditionalMixed
  rw [group_pair_projected Q P.plan d s _ _ true false far,group_vacancy_mean P.plan d s]
  rfl

/-- Full relative error bound for one entry/occupancy times one
vacancy across both protection and local matching rounds. Separation
is checked separately on the fixed port protections and on the
realized copy cones; a nonlocal choice of initial coloring is never
assumed independent. -/
theorem PinBank.outer_entry_vacancy (B : PinBank l r) (n d : Nat) (s keepProb : Rat)
    (s0 : 0≤s) (s1 : s≤1) (k0 : 0≤keepProb) (k1 : keepProb≤1)
    (lo ε : Rat) (lo0 : 0≤lo) (low : lo≤((1:Rat)/2)*(s-2*s^(d+1)))
    (ε0 : 0≤ε) (ε1 : ε≤1) (gain : 1-ε≤((2^n:Nat):Rat)*lo^n)
    (T V : Line l r→Bool) (a b : Port l r)
    (tPort : ∀ e,T e=true→touch a e) (vPort : ∀ e,V e=true→touch b e)
    (U : List (Port l r)) (nd : U.Nodup) (reads : forecastReads B.lines T ⊆ U)
    (protectSep : ∀ a∈forecastReads B.lines V,a∉forecastReads B.lines T)
    (far : ∀ keep,B.fiberFar n d keep T V v g) :
    let a0 := expectation (fun _ => keepProb) U (B.forecast n T)
    let b0 := expectation (fun _ => keepProb) U (B.forecast n V)
    let out := expectation (fun _ => keepProb) U (B.conditionalMixed n d s T V)
    a0*(1-b0)-ε*a0≤out ∧ out≤a0*(1-b0)+ε*a0 := by
  have tEx e f he hf := (share_iff e f).mpr ⟨a,tPort e he,tPort f hf⟩
  have vEx e f he hf := (share_iff e f).mpr ⟨b,vPort e he,vPort f hf⟩
  have domain (w : Port l r→Bool) :
      0≤B.forecast n T w ∧ 0≤B.forecast n V w ∧ B.forecast n V w≤1 :=
    ⟨B.forecast_nonneg n T w,B.forecast_nonneg n V w,B.forecast_cap n V w b vPort⟩
  have r (w : Port l r→Bool) :
      ((1-ε)*B.forecast n T w≤B.conditionalOccupancy n d s T w ∧
        B.conditionalOccupancy n d s T w≤B.forecast n T w) ∧
      ((1-ε)*B.forecast n V w≤B.conditionalOccupancy n d s V w ∧
        B.conditionalOccupancy n d s V w≤B.forecast n V w) := by
    have a' := B.occupancy_forecast n d s s0 s1 lo lo0 low T tEx w
    have b' := B.occupancy_forecast n d s s0 s1 lo lo0 low V vEx w
    exact ⟨⟨Rat.le_trans (Rat.mul_le_mul_of_nonneg_right gain (domain w).1) a'.1,a'.2⟩,
      ⟨Rat.le_trans (Rat.mul_le_mul_of_nonneg_right gain (domain w).2.1) b'.1,b'.2⟩⟩
  have est := average_protected_entry_vacancy (fun _ => keepProb) U (fun _ _ => ⟨k0,k1⟩)
    ε ε0 ε1 _ _ _ _ domain r
  have ref := forecast_product B.lines (2^n) keepProb (fun e => B.scale*B.mass e) T V U nd reads protectSep
  have joint : B.conditionalMixed n d s T V=(fun w =>
      B.conditionalOccupancy n d s T w*(1-B.conditionalOccupancy n d s V w)) :=
    funext (fun w => B.conditional_mixed_factor n d s T V w (far w))
  change _≤expectation (fun _ => keepProb) U (B.conditionalMixed n d s T V) ∧
    expectation (fun _ => keepProb) U (B.conditionalMixed n d s T V)≤_
  rw [joint]
  have fx : expectation (fun _ => keepProb) U (fun w => B.forecast n T w*(1-B.forecast n V w))=
      expectation (fun _ => keepProb) U (B.forecast n T)*
        (1-expectation (fun _ => keepProb) U (B.forecast n V)) := ref
  rw [←fx]
  exact est

end BHPT.AtomPrep.PinMerge
