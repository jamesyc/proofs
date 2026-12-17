module
public import BHPT.TerminalNativeMark
public import BHPT.AtomColorForecastError

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor
variable {v g c : Nat}

/-- Keep the true dependence of the merge on the outer protection tape.
The other-slot mark only factors in the forecast. The uniform conditional
loss is charged on the marked event, not on every outer outcome. -/
theorem merged_normal_slot_protected_mark (B : NativeBank v g)
    (n d : Nat) (s pA pB lo e : Rat)
    (s0 : 0≤s) (s1 : s≤1) (pA0 : 0≤pA) (pA1 : pA≤1)
    (pB0 : 0≤pB) (pB1 : pB≤1) (lo0 : 0≤lo)
    (low : lo≤((1:Rat)/2)*(s-2*s^(d+1))) (e0 : 0≤e)
    (gain : 1-e≤((2^n:Nat):Rat)*lo^n)
    (i : Fin g) (y z : Fin v) (away : z≠y) (S : ColorStock c) (a : Fin c)
    (pv : S.protMass=1-shoreKeep pA pB (guestSlotPort i y))
    (iv : S.idealVacant=nativeDyadicVacancyShore B n pA pB (guestSlotPort i y)) :
    Box (expectation (shoreKeep pA pB) (allNativePorts v g) (fun k =>
      B.conditionalColor n d s k (guestSlotPort i y) S a*
        indicator (!(k (guestSlotPort i z))))-S.wanted a*(1-pB)) (e*(1-pB)) := by
  let u := guestSlotPort i y
  let zt := guestSlotPort i z
  let U := allNativePorts v g
  let P : NativePort v g→Rat := shoreKeep pA pB
  let f := nativeColorForecast B n u S a
  let F := fun k => B.conditionalColor n d s k u S a
  let m := fun (k : NativePort v g→Bool) => indicator (!(k zt))
  have prob (x : NativePort v g) (_ : x∈U) : 0≤P x ∧ P x≤1 :=
    shore_keep_bounds pA pB pA0 pA1 pB0 pB1 x
  have fact : expectation P U (fun k => f k*m k)=S.wanted a*(1-pB) :=
    normal_slot_protected_mark B n pA pB i i y z away S a pv iv
  have mass : expectation P U m=1-pB := by
    change expectation P U (fun k => indicator (!(k zt)))=_
    rw [show (fun k : NativePort v g→Bool => indicator (!(k zt)))=
      (fun k => 1-indicator (k zt)) by funext k; exact indicator_complement _,expectation_sub,exp_const,
      coin_address_mean _ _ (addresses_nodup _ _) zt (address_mem zt)]
    rfl
  have close (k) := native_color_forecast_error B n d s lo e s0 s1 lo0 low e0 gain u S a k
  have mark0 (k) : 0≤m k := by
    change 0≤indicator (!(k zt))
    cases k zt <;> decide
  have lim (k) : (f k-e)*m k≤F k*m k ∧ F k*m k≤(f k+e)*m k := by
    have b := close k
    exact ⟨Rat.mul_le_mul_of_nonneg_right (by have c := b.1; change -e≤F k-f k at c; grind) (mark0 k),
      Rat.mul_le_mul_of_nonneg_right (by have c := b.2; change F k-f k≤e at c; grind) (mark0 k)⟩
  have l := exp_mono P U prob _ _ (fun k => (lim k).1)
  have r := exp_mono P U prob _ _ (fun k => (lim k).2)
  have ll : (fun k => (f k-e)*m k)=(fun k => f k*m k-e*m k) := by funext k; grind
  have rr : (fun k => (f k+e)*m k)=(fun k => f k*m k+e*m k) := by funext k; grind
  rw [ll,expectation_sub,exp_scale,mass,fact] at l
  rw [rr,exp_add,exp_scale,mass,fact] at r
  change Box (expectation P U (fun k => F k*m k)-_ ) _
  exact ⟨by grind,by grind⟩

end BHPT.AtomPrep.PinMerge
