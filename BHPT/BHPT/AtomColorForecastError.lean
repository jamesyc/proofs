module
public import BHPT.AtomOuterForecast

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g c : Nat}

theorem native_forecast_zero_at_protection (B : NativeBank v g) (n : Nat) (u : NativePort v g)
    (keep : NativePort v g→Bool) (h : keep u=false) :
    B.forecast n (fun e => decide (touch u e)) keep=0 := by
  change (((B.lines.filter (fun e => decide (touch u e))).map
    (fun e => copyFrequency (2^n) (B.liveWeight keep e))).sum)=0
  have e (a : Line (Edge.complete v).length (slotTable g v).length)
      (ha : a∈B.lines.filter (fun e => decide (touch u e))) :
      copyFrequency (2^n) (B.liveWeight keep a)=0 := by
    have t : touch u a := of_decide_eq_true (List.mem_filter.mp ha).2
    rw [protected_weight_zero B keep h t]
    unfold copyFrequency
    rw [copyZero]
    exact Rat.zero_mul _
  rw [List.map_congr_left e,rat_sum_const,Rat.mul_zero]

theorem native_forecast_unit (B : NativeBank v g) (n : Nat) (u : NativePort v g)
    (S : ColorStock c) (a : Fin c) (keep : NativePort v g→Bool) :
    0≤nativeColorForecast B n u S a keep ∧ nativeColorForecast B n u S a keep≤1 := by
  have b := ordinary_color_probability S a
  have f0 := B.forecast_nonneg n (fun e => decide (touch u e)) keep
  have f1 := B.forecast_cap n (fun e => decide (touch u e)) keep u (fun _ h => of_decide_eq_true h)
  cases p : keep u
  · have e : nativeColorForecast B n u S a keep=indicator (decide (a=S.terminal)) := by
      unfold nativeColorForecast
      rw [native_forecast_zero_at_protection B n u keep p,p]
      simp only [Bool.not_false,indicator]
      grind
    rw [e,indicator]
    split <;> exact ⟨by decide,by decide⟩
  · have e : nativeColorForecast B n u S a keep=
        S.onOrdinary a*(1-B.forecast n (fun e => decide (touch u e)) keep) := by
      unfold nativeColorForecast
      simp only [p,Bool.not_true,indicator,Bool.false_eq_true,ite_false,Rat.mul_zero,Rat.zero_add]
      grind
    rw [e]
    exact ⟨Rat.mul_nonneg b.1 (by grind), by
      have g := Rat.mul_le_mul_of_nonneg_left (show 1-B.forecast n (fun e => decide (touch u e)) keep≤1 by grind) b.1
      rw [Rat.mul_one] at g
      exact Rat.le_trans g b.2⟩

theorem conditional_color_in_unit (B : NativeBank v g) (n d : Nat) (s : Rat)
    (s0 : 0≤s) (s1 : s≤1) (u : NativePort v g) (S : ColorStock c)
    (a : Fin c) (keep : NativePort v g→Bool) :
    0≤B.conditionalColor n d s keep u S a ∧ B.conditionalColor n d s keep u S a≤1 := by
  let P := B.prepared n keep
  let L := planAddresses P.colored.length n
  have law : ∀ k∈L,0≤planProb s k ∧ planProb s k≤1 := by
    intro k _
    exact tagged_law s s0 s1 k.2
  have shape (w : PlanAddress P.colored.length→Bool) :
      0≤S.byState (B.portState n d keep u w) (some a) ∧
        S.byState (B.portState n d keep u w) (some a)≤1 := by
    have h := by_state_normalized S (B.portState n d keep u w)
    refine ⟨h.1 _,?_⟩
    have b := one_mem_le_sum _ _ (fun j _ => h.1 j) (color_alphabet_mem (some a))
    rwa [h.2] at b
  have lo := exp_mono (planProb s) L law (fun _ => 0)
    (fun w => S.byState (B.portState n d keep u w) (some a)) (fun w => (shape w).1)
  have hi := exp_mono (planProb s) L law
    (fun w => S.byState (B.portState n d keep u w) (some a)) (fun _ => 1) (fun w => (shape w).2)
  rw [exp_const] at lo hi
  exact ⟨lo,hi⟩

/-- Tracking a color through the true pin matching pays only the
forecasted occupancy loss, not an independent error for every
possible copy. -/
theorem native_color_forecast_error (B : NativeBank v g) (n d : Nat) (s lo e : Rat)
    (s0 : 0≤s) (s1 : s≤1) (lo0 : 0≤lo) (lo1 : lo≤((1:Rat)/2)*(s-2*s^(d+1)))
    (e0 : 0≤e) (gain : 1-e≤((2^n:Nat):Rat)*lo^n)
    (u : NativePort v g) (S : ColorStock c) (a : Fin c) (keep : NativePort v g→Bool) :
    Box (B.conditionalColor n d s keep u S a-nativeColorForecast B n u S a keep) e := by
  let test := fun f => decide (touch u f)
  let q := B.forecast n test keep
  let t := B.conditionalOccupancy n d s test keep
  have exclus x y hx hy : Share x y :=
    (share_iff x y).mpr ⟨u,of_decide_eq_true hx,of_decide_eq_true hy⟩
  have r := B.occupancy_forecast n d s s0 s1 lo lo0 lo1 test exclus keep
  have q0 : 0≤q := B.forecast_nonneg n test keep
  have q1 : q≤1 := B.forecast_cap n test keep u (fun _ h => of_decide_eq_true h)
  have l := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right gain q0) r.1
  have hi : t≤q := r.2
  have h : 0≤q-t ∧ q-t≤e := by
    have q' := Rat.mul_le_mul_of_nonneg_left q1 e0
    change (1-e)*q≤t at l
    exact ⟨by grind,by grind⟩
  have eq : B.conditionalColor n d s keep u S a-nativeColorForecast B n u S a keep=
      S.onOrdinary a*(q-t) := by
    rw [B.inner_color_identity n d s keep u S a,B.vacancy_exact n d s keep u]
    unfold nativeColorForecast
    let b := indicator (decide (a=S.terminal))*indicator (!(keep u))
    let z := indicator (!(keep u))
    change (b+S.onOrdinary a*(1-t-z))-(b+S.onOrdinary a*(1-q-z))=S.onOrdinary a*(q-t)
    grind
  rw [eq]
  have ord := ordinary_color_probability S a
  have pos := Rat.mul_nonneg ord.1 h.1
  have up := Rat.mul_le_mul_of_nonneg_right ord.2 h.1
  rw [Rat.one_mul] at up
  exact ⟨by grind,Rat.le_trans up h.2⟩

end BHPT.AtomPrep.PinMerge
