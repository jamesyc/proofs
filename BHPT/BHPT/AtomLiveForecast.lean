module
public import BHPT.AtomLiveJoint
public import BHPT.AtomColorJointLaw

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble
variable {v g c : Nat}

theorem AtomTupleForecast.outer_read_value (J : AtomTupleForecast v g c)
    (B : NativeBank v g) (n : Nat) (stock : NativePort v g→ColorStock c) (keep : NativePort v g→Bool) :
    scoreOf (J.reads B n stock) keep=
      ((labelTuples v J.free).map (fun T => if J.legal T then J.weight T*
        productValue ((J.tagsAt T).map (nativeForecastTerm B n stock)) keep else 0)).sum := by
  unfold scoreOf AtomTupleForecast.reads tupleForecastFamily AtomTupleForecast.tagsAt
  simp only [List.map_map,Function.comp_def,tupleForecastScore,tupleForecastReadList]

theorem AtomTupleForecast.conditional_forecast_close (J : AtomTupleForecast v g c)
    (B : NativeBank v g) (home : Fin g→Fin v→Prop) (names : B.named home)
    (n d : Nat) (s lo e : Rat) (s0 : 0≤s) (s1 : s≤1) (lo0 : 0≤lo)
    (lo1 : lo≤((1:Rat)/2)*(s-2*s^(d+1))) (e0 : 0≤e) (gain : 1-e≤((2^n:Nat):Rat)*lo^n)
    (keep : NativePort v g→Bool) (stock : NativePort v g→ColorStock c)
    (far : ∀ T∈labelTuples v J.free,J.legal T=true→(J.tagsAt T).Pairwise fun u w =>
      ¬PairWithin (hubIncidence home) (4*(n*(d+1))+2)
        (atomPair (literalPort u.1)) (atomPair (literalPort w.1))) :
    Box (expectation (planProb s) (planAddresses (B.prepared n keep).colored.length n)
        (scoreOf (J.mergeRows B n d keep stock))-scoreOf (J.reads B n stock) keep)
      (((v^J.free:Nat):Rat)*(J.range*((J.tags.length:Rat)*e))) := by
  rw [J.merge_to_forecast B home names n d s keep stock far,J.outer_read_value]
  let L := labelTuples v J.free
  let A := fun T => if J.legal T then J.weight T*
    ((J.tagsAt T).map (fun u => B.conditionalColor n d s keep u.1 (stock u.1) u.2)).prod else 0
  let F := fun T => if J.legal T then J.weight T*
    productValue ((J.tagsAt T).map (nativeForecastTerm B n stock)) keep else 0
  let η := J.range*((J.tags.length:Rat)*e)
  change Box ((L.map A).sum-(L.map F).sum) (((v^J.free:Nat):Rat)*η)
  have pt (T : List (Fin v)) (_ : T∈L) : Box (A T-F T) η := by
    by_cases ok : J.legal T=true
    · dsimp only [A,F]
      simp only [ite_eq_left ok]
      have m := unit_products_error (J.tagsAt T)
        (fun t => B.conditionalColor n d s keep t.1 (stock t.1) t.2)
        (fun t => nativeColorForecast B n t.1 (stock t.1) t.2 keep) e
        (fun t _ => conditional_color_in_unit B n d s s0 s1 t.1 (stock t.1) t.2 keep)
        (fun t _ => native_forecast_unit B n t.1 (stock t.1) t.2 keep)
        (fun t _ => native_color_forecast_error B n d s lo e s0 s1 lo0 lo1 e0 gain t.1 (stock t.1) t.2 keep)
      have q := (J.weightBound T).mul m
      simp only [AtomTupleForecast.tagsAt,List.length_map] at q
      have eq : productValue ((J.tagsAt T).map (nativeForecastTerm B n stock)) keep=
          ((J.tagsAt T).map (fun t => nativeColorForecast B n t.1 (stock t.1) t.2 keep)).prod := by
        simp only [productValue,List.map_map,Function.comp_def,nativeForecastTerm]
      rw [eq]
      have eq := show J.weight T*((((J.tagsAt T).map
          (fun u => B.conditionalColor n d s keep u.1 (stock u.1) u.2)).prod)-
          ((J.tagsAt T).map (fun u => nativeColorForecast B n u.1 (stock u.1) u.2 keep)).prod)=
          J.weight T*((J.tagsAt T).map
            (fun u => B.conditionalColor n d s keep u.1 (stock u.1) u.2)).prod-
          J.weight T*((J.tagsAt T).map (fun u => nativeColorForecast B n u.1 (stock u.1) u.2 keep)).prod by grind
      exact eq ▸ q
    · simp only [A,F,ite_eq_right ok,Rat.sub_self]
      have η0 : 0≤η := Rat.mul_nonneg J.range0 (Rat.mul_nonneg Rat.natCast_nonneg e0)
      exact ⟨by grind,η0⟩
  have h := sum_box L (fun T => A T-F T) (fun _ => η) pt
  rw [rat_sum_map_sub,rat_sum_const,label_tuple_count] at h
  exact h

theorem AtomTupleForecast.outer_mean_product (J : AtomTupleForecast v g c)
    (B : NativeBank v g) (home : Fin g→Fin v→Prop) (names : B.named home)
    (n : Nat) (stock : NativePort v g→ColorStock c) (U : List (NativePort v g)) (nd : U.Nodup)
    (p : NativePort v g→Rat)
    (cover : ∀ T∈labelTuples v J.free,J.legal T=true→∀ t∈J.tagsAt T,nativeForecastNeighborhood B t.1⊆U)
    (far : ∀ T∈labelTuples v J.free,J.legal T=true→(J.tagsAt T).Pairwise fun u w =>
      ¬PairWithin (hubIncidence home) 4 (atomPair (literalPort u.1)) (atomPair (literalPort w.1))) :
    expectation p U (scoreOf (J.reads B n stock))=
      ((labelTuples v J.free).map (fun T => if J.legal T then J.weight T*
        ((J.tagsAt T).map (fun t => expectation p U (nativeColorForecast B n t.1 (stock t.1) t.2))).prod else 0)).sum := by
  rw [funext (J.outer_read_value B n stock),expectation_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro T hT
  by_cases yes : J.legal T=true
  · simp only [ite_eq_left yes,exp_scale]
    have q := outer_native_color_product B home names n U nd p stock
      (J.tagsAt T) (cover T hT yes) (far T hT yes)
    exact congrArg (J.weight T*·) (by simpa only [List.map_map,Function.comp_def,nativeForecastTerm] using q)
  · simp only [ite_eq_right yes,exp_const]

end BHPT.AtomPrep.PinMerge
