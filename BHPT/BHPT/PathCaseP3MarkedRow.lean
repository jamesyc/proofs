module
public import BHPT.PathCaseP3MarkedMean

@[expose] public section

/-! The P3 row observable uses real protected graph edges. The original
vertex tested against marks cannot be a fixed pin hub in that guest;
then the tested physical edge is not read by the normal-slot forecast.
This proves factorization before random ordinary matching is realized. -/
namespace BHPT.PathCase.RawThin
open BHPT.AtomPrep BHPT.AtomPrep.PinMerge BHPT.Coins BHPT.Nibble BHPT.AtomPrep.PinColor
variable {v g c : Nat}

private theorem edge_same_end {x y z : Fin v} {a : x≠z} {b : y≠z}
    (h : Edge.ofDistinct x z a=Edge.ofDistinct y z b) : x=y := by
  unfold Edge.ofDistinct at h
  split at h <;> split at h
  · exact congrArg (fun p=>(p:Fin v×Fin v).1) (congrArg Subtype.val h)
  · exact False.elim (a (congrArg (fun p=>(p:Fin v×Fin v).1) (congrArg Subtype.val h)))
  · exact False.elim (a (congrArg (fun p=>(p:Fin v×Fin v).2) (congrArg Subtype.val h)))
  · exact congrArg (fun p=>(p:Fin v×Fin v).2) (congrArg Subtype.val h)

theorem other_physical_not_in_slot (B : NativeBank v g) (home : Fin g→Fin v→Prop)
    (named : B.named home) (i : Fin g) (x y : Fin v) (ne : x≠y) (away : ¬home i x) :
    physicalPort (Edge.ofDistinct x y ne)∉nativeForecastNeighborhood B (guestSlotPort i y) := by
  intro hit
  rcases List.mem_cons.mp hit with he|h
  · exact Sum.inl_ne_inr he
  obtain ⟨e,he,h⟩ := List.mem_flatMap.mp h
  have ht : touch (guestSlotPort i y) e := of_decide_eq_true (List.mem_filter.mp he).2
  obtain ⟨a,rfl,ha⟩ := named e (List.mem_filter.mp he).1
  have rightEq : guestSlotPort i y=right (pinLine a) := ht.resolve_left (fun e=>Sum.inr_ne_inl e)
  have lt : physicalPort (g:=g) (Edge.ofDistinct x y ne)=left (pinLine a) :=
    (List.mem_cons.mp h).resolve_right (fun e=>Sum.inl_ne_inr (List.mem_singleton.mp e))
  have eq : (i,y)=(a.guest,a.tip) := by
    have h := congrArg literalPort rightEq
    rw [guest_slot_literal,literal_right] at h
    exact Sum.inr.inj h
  have v : Edge.ofDistinct x y ne=a.edge := by
    have h := congrArg literalPort lt
    rw [physical_port_literal,literal_left] at h
    exact Sum.inl.inj h
  have yy : y=a.tip := congrArg Prod.snd eq
  subst y
  have z : x=a.host := edge_same_end v
  have gg : i=a.guest := congrArg Prod.fst eq
  rw [gg,z] at away
  exact away ha

private theorem singleton_edge_mark (q ρ : Rat) (s : Fin g→Rat) (ρ0 : 0<ρ)
    (R : List (NativePort v g)) (F : (NativePort v g→Bool)→Rat) (reads : Reads R F)
    (e : Edge v) (away : physicalPort e∉R) :
    expectation (probability q ρ s) (coordinates v g)
      (fun ω=>F (realKeep ω)*indicator (raw ω (.inl e))) =
      expectation (keepLaw q ρ) (allNativePorts v g) F*q := by
  have same (ω : Address v g→Bool) : takes [(.inl e,true)] (raw ω)=raw ω (.inl e) := by
    simp [takes,validBit]
  simp only [←same]
  have h := factor_native_raw q ρ s ρ0 R F reads [(.inl e,true)]
    (by simp) (fun a ha=>by have he := List.mem_singleton.mp ha; rw [he]; exact away)
  simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,rawLaw,prescribedWeight,Rat.mul_one] using h

theorem ordinary_P3_row_mean (B : NativeBank v g) (n : Nat) (home : Fin g→Fin v→Prop)
    (named : B.named home) (q ρ : Rat) (s : Fin g→Rat) (ρ0 : 0<ρ)
    (i : Fin g) (x : Fin v) (away : ¬home i x)
    (Y : List {y : Fin v // x≠y}) (S : Fin v→ColorStock c) (ink : Fin c) (beta : Fin v→Rat)
    (pv : ∀ y,(S y).protMass=1-keepLaw q ρ (guestSlotPort i y))
    (iv : ∀ y,(S y).idealVacant=nativeDyadicVacancyShore B n (1-q) (1-ρ) (guestSlotPort i y))
    (stock : ∀ y∈Y,0<(S y.val).wanted ink) :
    expectation (probability q ρ s) (coordinates v g) (fun ω=>
      (Y.map fun y => (beta y.val/(S y.val).wanted ink)*
        (nativeColorForecast B n (guestSlotPort i y.val) (S y.val) ink (realKeep ω)*
          indicator (AdjBit (rawGraph (raw ω)) x y.val))).sum) =
      q*(Y.map fun y=>beta y.val).sum := by
  rw [expectation_sum,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  have e (ω : Address v g→Bool) :
      AdjBit (rawGraph (raw ω)) x y.val=raw ω (.inl (Edge.ofDistinct x y.val y.property)) :=
    Bool.eq_iff_iff.mpr ((adjBit_true ..).trans (raw_adj _ y.property))
  simp only [e,exp_scale]
  rw [singleton_edge_mark q ρ s ρ0 _ _ (native_color_forecast_reads B n _ (S y.val) ink)
    (Edge.ofDistinct x y.val y.property) (other_physical_not_in_slot B home named i x y.val y.property away)]
  have p : keepLaw q ρ (v:=v) (g:=g)=shoreKeep (1-q) (1-ρ) := rfl
  rw [p,prepared_color_raw_mean_shore B n (1-q) (1-ρ) _ (S y.val) (p ▸ pv y.val) (iv y.val),
    ←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt (stock y hy)),Rat.mul_comm]

end BHPT.PathCase.RawThin
