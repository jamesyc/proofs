module
public import BHPT.AtomAnchorQueryNorm

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g c : Nat}

def nativePinMass (B : NativeBank v g) (u : NativePort v g) : Rat :=
  ((B.lines.filter (fun e => decide (touch u e))).map B.mass).sum

def nativeDyadicVacancy (B : NativeBank v g) (n : Nat) (s : Rat) (u : NativePort v g) : Rat :=
  1-expectation (fun _ => s) (allNativePorts v g) (B.forecast n (fun e => decide (touch u e)))

theorem native_dyadic_vacancy_floor (B : NativeBank v g) (n : Nat) (s ζ : Rat)
    (s0 : 0<s) (s1 : s≤1) (ζ0 : 0≤1+ζ) (scale : B.scale=inflation s ζ) (u : NativePort v g) :
    1-(1+ζ)*nativePinMass B u≤nativeDyadicVacancy B n s u := by
  have nd : (allNativePorts v g).Nodup := addresses_nodup _ _
  have mem (x : NativePort v g) : x∈allNativePorts v g := address_mem x
  unfold nativeDyadicVacancy nativePinMass PinBank.forecast PinColor.forecast
  rw [expectation_sum,←rat_sum_map_scale]
  have m := rat_sum_map_le
    (B.lines.filter (fun e => decide (touch u e)))
    (fun e => expectation (fun _ => s) (allNativePorts v g)
      (fun keep => copyFrequency (2^n) (B.liveWeight keep e)))
    (fun e => (1+ζ)*B.mass e) (fun e he => by
      simpa only [PinBank.liveWeight,PinColor.restricted,scale] using
        (protected_intensity (allNativePorts v g) nd e
          (mem (left e)) (mem (right e)) (2^n) (Nat.pow_pos (by decide))
          s ζ (B.mass e) s0 s1 ζ0 (B.mass_nonneg e (List.mem_filter.mp he).1)).1)
  have one : (1:Rat)≤1 := Rat.le_refl
  simpa only [Rat.sub_eq_add_neg,PinBank.liveWeight,PinColor.restricted] using rat_add_le one (Rat.neg_le_neg m)

theorem native_dyadic_color_mean (B : NativeBank v g) (n : Nat) (s : Rat) (u : NativePort v g)
    (S : ColorStock c) (p : S.protMass=1-s) (a : Fin c) :
    expectation (fun _ => s) (allNativePorts v g) (nativeColorForecast B n u S a)=
      S.achieved (nativeDyadicVacancy B n s u) a := by
  unfold nativeColorForecast nativeDyadicVacancy ColorStock.achieved ColorStock.prepaid
  have nd : (allNativePorts v g).Nodup := addresses_nodup _ _
  have protect :
      expectation (fun _ => s) (allNativePorts v g) (fun k => indicator (!(k u)))=1-s := by
    simp only [indicator_complement,expectation_sub,exp_const,
      coin_address_mean _ _ nd u (address_mem u)]
  rw [exp_add,exp_scale,exp_scale,expectation_sub,expectation_sub,exp_const,protect,p]
  by_cases h : a=S.terminal
  · simp only [h,decide_true,indicator,ite_true,Rat.one_mul]
    grind
  · simp only [h,decide_false,indicator,Bool.false_eq_true,ite_false,Rat.zero_mul]
    grind

/-- The ideal color vacancy can be the *actual exact dyadic
outer mean*. Earlier rounded protection bookkeeping supplies
a lower budget, so the ordinary tags have exactly their desired
unconditional forecast; the separate live merge error is still
paid by the joint sampler. -/
def preparedNativeColors (B : NativeBank v g) (n : Nat) (s ζ : Rat) (u : NativePort v g)
    (s0 : 0<s) (s1 : s≤1) (ζ0 : 0≤1+ζ) (scale : B.scale=inflation s ζ)
    (terminal : Fin c) (want : Fin c→Rat)
    (stock : ((List.finRange c).map want).sum≤1-(1+ζ)*nativePinMass B u)
    (gap : 1-s<1-(1+ζ)*nativePinMass B u)
    (term : 1-s≤want terminal) (wn : ∀ a,0≤want a) : ColorStock c where
  terminal := terminal
  wanted := want
  protMass := 1-s
  idealVacant := nativeDyadicVacancy B n s u
  prot0 := by grind
  denom_pos := by
    have h := native_dyadic_vacancy_floor B n s ζ s0 s1 ζ0 scale u
    grind
  wanted_nonneg := wn
  terminal_room := term
  total_room := Rat.le_trans stock (native_dyadic_vacancy_floor B n s ζ s0 s1 ζ0 scale u)

theorem prepared_color_raw_mean (B : NativeBank v g) (n : Nat) (s : Rat) (u : NativePort v g)
    (S : ColorStock c) (pv : S.protMass=1-s) (iv : S.idealVacant=nativeDyadicVacancy B n s u) (a : Fin c) :
    expectation (fun _ => s) (allNativePorts v g) (nativeColorForecast B n u S a)=S.wanted a := by
  rw [native_dyadic_color_mean B n s u S pv a,←iv,color_ideal_identity]

theorem prepared_color_density_one (B : NativeBank v g) (n : Nat) (s : Rat) (u : NativePort v g)
    (S : ColorStock c) (pv : S.protMass=1-s) (iv : S.idealVacant=nativeDyadicVacancy B n s u)
    (a : Fin c) (pos : 0<S.wanted a) :
    expectation (fun _ => s) (allNativePorts v g) (nativeColorForecast B n u S a)*(S.wanted a)⁻¹=1 := by
  rw [prepared_color_raw_mean B n s u S pv iv a,Rat.mul_inv_cancel _ (Rat.ne_of_gt pos)]

end BHPT.AtomPrep.PinMerge
