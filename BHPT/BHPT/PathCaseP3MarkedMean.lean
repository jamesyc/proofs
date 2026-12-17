module
public import BHPT.PathCaseRawThinNative
public import BHPT.TerminalNativeMark

@[expose] public section

/-! The P3 column marker uses the actual *thinned* raw protection
flags at every specified spectator host. Factor their literal tape
addresses out of the conditional ordinary-slot forecast. No part of
this argument asserts independence of accepted endpoints. -/
namespace BHPT.PathCase.RawThin
open BHPT.AtomPrep BHPT.AtomPrep.PinMerge BHPT.Coins BHPT.Nibble BHPT.AtomPrep.PinColor
variable {v g c : Nat}

def columnMark (i : Fin g) (Z : List (Fin v)) : List (RawAddress v g×Bool) :=
  Z.map (fun z=>(.inr (i,z),true))

theorem columnMark_eval (i : Fin g) (Z : List (Fin v)) (ω : Address v g→Bool) :
    takes (columnMark i Z) (raw ω)=Z.all (rawAllowed (raw ω) i) := by
  unfold columnMark takes
  rw [List.all_map]
  apply List.all_congr rfl
  intro x
  simp [Function.comp_apply,validBit,rawAllowed]

private theorem raw_written_reads (W : List (RawAddress v g×Bool)) :
    Reads (W.flatMap fun a=>fibers a.1) (fun ω=>indicator (takes W (raw ω))) := by
  intro ω ω' h
  apply congrArg indicator
  unfold takes
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  have E (a : RawAddress v g×Bool) (ha : a∈W) : raw ω a.1=raw ω' a.1 :=
    read_fiber (fun x hx=>h x (List.mem_flatMap.mpr ⟨a,ha,hx⟩))
  constructor <;> intro f a ha
  · rw [←E a ha]
    exact f a ha
  · rw [E a ha]
    exact f a ha

theorem columnMark_mean (q ρ : Rat) (s : Fin g→Rat) (ρ0 : 0<ρ)
    (i : Fin g) (Z : List (Fin v)) (nd : Z.Nodup) :
    expectation (probability q ρ s) (coordinates v g)
      (fun ω=>indicator (Z.all (rawAllowed (raw ω) i)))=(s i)^Z.length := by
  have h : ((columnMark i Z).map Prod.fst).Nodup := by
    simp only [columnMark,List.map_map,Function.comp_def]
    exact List.pairwise_map.mpr (nd.imp (fun neq eq=>neq (congrArg Prod.snd (Sum.inr.inj eq))))
  simp only [←columnMark_eval]
  rw [joint q ρ s ρ0 _ h]
  simp only [columnMark,List.map_map,Function.comp_def,rawLaw,prescribedWeight]
  have eq (X : List (Fin v)) : (X.map (fun _=>s i)).prod=(s i)^X.length := by
    induction X with
    | nil => simp
    | cons a X ih => simp only [List.map_cons,List.prod_cons,List.length_cons,ih,Rat.pow_succ,Rat.mul_comm]
  exact eq Z

/-- The full keep and auxiliary thinning reads, not just raw slot names,
are checked for disjointness before taking a product on the shared tape. -/
theorem factor_native_raw (q ρ : Rat) (s : Fin g→Rat) (ρ0 : 0<ρ)
    (R : List (NativePort v g)) (F : (NativePort v g→Bool)→Rat) (reads : Reads R F)
    (W : List (RawAddress v g×Bool)) (nd : (W.map Prod.fst).Nodup)
    (disj : ∀ a∈W,fromRaw a.1∉R) :
    expectation (probability q ρ s) (coordinates v g)
      (fun ω=>F (realKeep ω)*indicator (takes W (raw ω))) =
      expectation (keepLaw q ρ) (allNativePorts v g) F*
        (W.map fun a=>prescribedWeight (rawLaw q s a.1) (some a.2)).prod := by
  have Fread : Reads (R.map embed) (fun ω=>F (realKeep ω)) := by
    intro ω φ e
    apply reads
    intro u hu
    exact e (embed u) (List.mem_map.mpr ⟨u,hu,rfl⟩)
  rw [disjoint_reads_product _ _ (R.map embed) (W.flatMap fun a=>fibers a.1)
    distinct (fun a _=>member a) ?_ _ _ Fread (raw_written_reads W),
    keep_expectation,joint q ρ s ρ0 W nd]
  intro x hx hx'
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hx
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx'
  have p := fiber_of_member.mp hm
  change literalPort u=a.1 at p
  exact disj a ha ((literal_port_inj (p.trans (literal_back a.1).symm)) ▸ hu)

theorem factor_native_raw_column (q ρ : Rat) (s : Fin g→Rat) (ρ0 : 0<ρ)
    (R : List (NativePort v g)) (F : (NativePort v g→Bool)→Rat) (reads : Reads R F)
    (i : Fin g) (Z : List (Fin v)) (nd : Z.Nodup)
    (disj : ∀ z∈Z,guestSlotPort i z∉R) :
    expectation (probability q ρ s) (coordinates v g)
      (fun ω=>F (realKeep ω)*indicator (Z.all (rawAllowed (raw ω) i))) =
      expectation (keepLaw q ρ) (allNativePorts v g) F*(s i)^Z.length := by
  have xy : ((columnMark i Z).map Prod.fst).Nodup := by
    simp only [columnMark,List.map_map,Function.comp_def]
    exact List.pairwise_map.mpr (nd.imp (fun neq eq=>neq (congrArg Prod.snd (Sum.inr.inj eq))))
  simp only [←columnMark_eval]
  rw [factor_native_raw q ρ s ρ0 R F reads _ xy (fun a ha=>by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    exact disj z hz),←joint q ρ s ρ0 _ xy]
  simp only [columnMark_eval,columnMark_mean q ρ s ρ0 i Z nd]

theorem normal_slot_marked (B : NativeBank v g) (n : Nat) (q ρ : Rat) (s : Fin g→Rat) (ρ0 : 0<ρ)
    (i : Fin g) (y : Fin v) (Z : List (Fin v)) (nd : Z.Nodup) (away : y∉Z)
    (S : ColorStock c) (ink : Fin c)
    (pv : S.protMass=1-keepLaw q ρ (guestSlotPort i y))
    (iv : S.idealVacant=nativeDyadicVacancyShore B n (1-q) (1-ρ) (guestSlotPort i y)) :
    expectation (probability q ρ s) (coordinates v g)
      (fun ω=>nativeColorForecast B n (guestSlotPort i y) S ink (realKeep ω)*
        indicator (Z.all (rawAllowed (raw ω) i))) =
      S.wanted ink*(s i)^Z.length := by
  rw [factor_native_raw_column q ρ s ρ0 _ _ (native_color_forecast_reads B n _ S ink)
    i Z nd (fun z hz=>other_slot_not_in_forecast B i i y z (fun h=>away (h ▸ hz)))]
  have h : keepLaw q ρ (v:=v) (g:=g)=shoreKeep (1-q) (1-ρ) := rfl
  rw [h] at pv ⊢
  rw [prepared_color_raw_mean_shore B n (1-q) (1-ρ) _ S pv iv]

/-- P3 unconditional fractional column center for actual spectators
and the normalized ordinary slot forecast on the same tape. The
preassigned beta values are the intended marked exit mass in each
row. Each freely chosen ColorStock must be frozen before both draws. -/
theorem ordinary_P3_column_mean (B : NativeBank v g) (n : Nat)
    (q ρ : Rat) (s : Fin g→Rat) (ρ0 : 0<ρ)
    (I : List (Fin g)) (y : Fin v) (Z : List (Fin v)) (nd : Z.Nodup) (away : y∉Z)
    (S : Fin g→ColorStock c) (ink : Fin c) (beta : Fin g→Rat)
    (pv : ∀ i,(S i).protMass=1-keepLaw q ρ (guestSlotPort i y))
    (iv : ∀ i,(S i).idealVacant=nativeDyadicVacancyShore B n (1-q) (1-ρ) (guestSlotPort i y))
    (stock : ∀ i∈I,0<(S i).wanted ink) :
    expectation (probability q ρ s) (coordinates v g) (fun ω=>
      (I.map fun i => (beta i/(S i).wanted ink)*
        (nativeColorForecast B n (guestSlotPort i y) (S i) ink (realKeep ω)*
          indicator (Z.all (rawAllowed (raw ω) i)))).sum) =
      (I.map fun i=>beta i*(s i)^Z.length).sum := by
  rw [expectation_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  rw [exp_scale,normal_slot_marked B n q ρ s ρ0 i y Z nd away (S i) ink (pv i) (iv i),
    ←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt (stock i hi))]

end BHPT.PathCase.RawThin
