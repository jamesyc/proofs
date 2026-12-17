module
public import BHPT.AtomColorForecastShore
public import BHPT.AtomNativeTemplateTags

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor
variable {v g c : Nat}

/-- A guest-slot forecast reads only that slot on the slot shore;
all the other protection reads are physical pairs. This is stronger
than distance separation, which need not hold for these names. -/
theorem other_slot_not_in_forecast (B : NativeBank v g)
    (i j : Fin g) (y z : Fin v) (away : z≠y) :
    guestSlotPort i z∉nativeForecastNeighborhood B (guestSlotPort j y) := by
  intro mem
  have diff : guestSlotPort i z≠guestSlotPort j y := by
    intro eq
    have h := congrArg literalPort eq
    rw [guest_slot_literal,guest_slot_literal] at h
    exact away (congrArg Prod.snd (Sum.inr.inj h))
  rcases List.mem_cons.mp mem with q|rest
  · exact diff q
  unfold forecastReads at rest
  obtain ⟨e,he,hq⟩ := List.mem_flatMap.mp rest
  have hu : touch (guestSlotPort j y) e := of_decide_eq_true (List.mem_filter.mp he).2
  have eq : guestSlotPort j y=right e := by
    rcases hu with l|r
    · exact False.elim (Sum.inr_ne_inl l)
    · exact r
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with l|r
  · exact Sum.inr_ne_inl l
  · exact diff (r.trans eq.symm)

private theorem raw_other_slot_mark (pA pB : Rat) (R : List (NativePort v g)) (F : (NativePort v g→Bool)→Rat)
    (reads : Reads R F) (i : Fin g) (z : Fin v) (out : guestSlotPort i z∉R) :
    expectation (shoreKeep pA pB) (allNativePorts v g)
      (fun k => F k*indicator (!(k (guestSlotPort i z)))) =
      expectation (shoreKeep pA pB) (allNativePorts v g) F*(1-pB) := by
  let t := guestSlotPort i z
  let U := allNativePorts v g
  let p : NativePort v g→Rat := shoreKeep pA pB
  have nd : U.Nodup := addresses_nodup _ _
  have mark : Reads [t] (fun k => indicator (!(k t))) := by
    intro k l h
    change indicator (!(k t))=indicator (!(l t))
    rw [h t (by simp)]
  rw [disjoint_reads_product p U R [t] nd (fun x _ => address_mem x)
    (fun x mem => by
      simp only [List.mem_singleton] at mem
      subst x
      exact out) _ _ reads mark]
  have f : expectation p U (fun k => indicator (!(k t)))=1-p t := by
    simp only [indicator_complement,expectation_sub,exp_const,
      coin_address_mean _ _ nd t (address_mem t)]
  rw [f]
  rfl

/-- Exact first moment for the normal slot forecast times the actual
original protection bit at a different host. Both use one keep tape. -/
theorem normal_slot_protected_mark (B : NativeBank v g) (n : Nat) (pA pB : Rat)
    (i j : Fin g) (y z : Fin v) (away : z≠y) (S : ColorStock c) (a : Fin c)
    (pv : S.protMass=1-shoreKeep pA pB (guestSlotPort j y))
    (iv : S.idealVacant=nativeDyadicVacancyShore B n pA pB (guestSlotPort j y)) :
    expectation (shoreKeep pA pB) (allNativePorts v g) (fun k =>
      nativeColorForecast B n (guestSlotPort j y) S a k*indicator (!(k (guestSlotPort i z)))) =
      S.wanted a*(1-pB) := by
  rw [raw_other_slot_mark pA pB _ _ (native_color_forecast_reads B n _ S a) i z
      (other_slot_not_in_forecast B i j y z away),
    prepared_color_raw_mean_shore B n pA pB _ S pv iv]

/-- The free-pin counterpart of the normal-slot mark. The actual
protection addresses of a pin entry are a physical pair and its
own destination slot, so an original protection bit at another
host factors before dyadic rounding and local-merge errors are paid. -/
theorem pin_entry_protected_mark (n : Nat) (pA pB w : Rat) (a : PinName v g)
    (i : Fin g) (z : Fin v) (away : z≠a.tip) :
    let e := pinLine a
    expectation (shoreKeep pA pB) (allNativePorts v g) (fun k =>
      copyFrequency (2^n) (if k (left e) && k (right e) then w else 0)*
      indicator (!(k (guestSlotPort i z)))) =
      (pA*pB)*copyFrequency (2^n) w*(1-pB) := by
  intro e
  have reads : Reads [left e,right e] (fun k =>
      copyFrequency (2^n) (if k (left e) && k (right e) then w else 0)) := by
    intro k l agree
    change copyFrequency (2^n) (if k (left e) && k (right e) then w else 0)=
      copyFrequency (2^n) (if l (left e) && l (right e) then w else 0)
    rw [agree _ (by simp),agree _ (by simp)]
  have out : guestSlotPort i z∉[left e,right e] := by
    intro mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with h|h
    · exact Sum.inr_ne_inl h
    · have q := congrArg literalPort h
      change literalPort (guestSlotPort i z)=literalPort (right (pinLine a)) at q
      rw [guest_slot_literal,literal_right] at q
      exact away (congrArg Prod.snd (Sum.inr.inj q))
  rw [raw_other_slot_mark pA pB _ _ reads i z out,
    protected_entry_law_shore _ (addresses_nodup _ _) e (address_mem _) (address_mem _) pA pB w (2^n)]

/-- The weighted marked-slot ordinary census of §3a. The original
guest indices and their signed coefficients remain fixed across the
single tape, without requiring independence between the census terms. -/
theorem normal_slot_protected_census (B : NativeBank v g) (n : Nat) (pA pB : Rat)
    (y z : Fin v) (away : z≠y) (S : Fin g→ColorStock c) (a : Fin c) (w : Fin g→Rat)
    (pv : ∀ i,(S i).protMass=1-shoreKeep pA pB (guestSlotPort i y))
    (iv : ∀ i,(S i).idealVacant=nativeDyadicVacancyShore B n pA pB (guestSlotPort i y)) :
    expectation (shoreKeep pA pB) (allNativePorts v g) (fun k =>
      ((List.finRange g).map fun i => w i*(nativeColorForecast B n (guestSlotPort i y)
        (S i) a k*indicator (!(k (guestSlotPort i z))))).sum) =
      ((List.finRange g).map fun i => w i*((S i).wanted a*(1-pB))).sum := by
  rw [expectation_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [exp_scale,normal_slot_protected_mark B n pA pB i i y z away (S i) a (pv i) (iv i)]

end BHPT.AtomPrep.PinMerge
