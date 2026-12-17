module
public import BHPT.AtomAnchorQueryNorm

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g c : Nat}

theorem edge_of_distinct_swap_at {x y : Fin v} (ne : x≠y) :
    Edge.ofDistinct x y ne=Edge.ofDistinct y x ne.symm := by
  have z : x.val≠y.val := fun e => ne (Fin.ext e)
  apply Subtype.ext
  unfold Edge.ofDistinct
  by_cases lt : x.val<y.val
  · have n : ¬ y.val<x.val := by omega
    rw [dite_eq_left lt,dite_eq_right n]
  · have n : y.val<x.val := by omega
    rw [dite_eq_right lt,dite_eq_left n]

theorem NativeAnchorPaint.direct_symmetric (P : NativeAnchorPaint v g c)
    (st : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool)
    (x y : Fin v) : (P.tags st σ).direct x y=(P.tags st σ).direct y x := by
  by_cases neq : x≠y
  · simp only [NativeAnchorPaint.tags,dite_eq_left neq,dite_eq_left neq.symm,edge_of_distinct_swap_at neq]
  · have e := Decidable.not_not.mp neq
    subst y
    rfl

/-- Weighted predecessor test (E). The extra direct tag has the
target fixed and the predecessor's image varying; it shares
the same tape and normalization as the denominator. Omitting
near images and currently forbidden images are two different
paid losses. The calibrated numerator score is still an input. -/
theorem NativeAnchorPaint.new_predecessor_average (P : NativeAnchorPaint v g c)
    (z target : Fin v) (W allowed : Fin v→Bool) (i : Fin g) (D : List (Fin v))
    (M : Rat) (M0 : 0≤M)
    (room : ∀ y,Box (P.queryCoeff (fun _ => 1) i (D++[target]) y) M)
    (st : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool)
    (C η pred δ ε : Rat) (bounded : (P.tags st σ).Bounded C) (two : D.length≤2)
    (full : Box (anchorSum ((P.tags st σ).raw i D)-(v:Rat)) (η*(v:Rat)))
    (roomDenom : η*(v:Rat)+(anchorReject allowed:Rat)*C^4≤(v:Rat)/2)
    (sample : Box (scoreOf ((P.queryForecast z W (fun _ => 1) i (D++[target]) M M0 room).colorRows P.stock st) σ-pred) δ)
    (mean : Box (pred-1) ε) :
    Box (anchorObserve ((P.tags st σ).raw i D) allowed (fun y => (P.tags st σ).direct target y)-1)
      ((η*C+2*((anchorReject allowed:Rat)*C^4)*C/(v:Rat))+
        ((δ+ε)+(anchorReject W:Rat)*(C^4*C)/(v:Rat))) := by
  let T := P.tags st σ
  let F := T.raw i D
  let b := fun y => T.direct target y
  let N := (v:Rat)
  have v0 : 0<v := Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt
  have N0 : 0<N := Rat.natCast_pos.mpr v0
  have inv0 := Rat.le_of_lt (Rat.inv_pos.mpr N0)
  have C0 : 0≤C := by have u := bounded.one; grind
  have interval := T.raw_interval bounded i D two
  have tight (y) : Box (b y) C := by
    have s := bounded.direct target y
    exact ⟨by grind,s.2⟩
  have drop := weighted_anchor_reject F W b (C^4) C interval tight
  have lost := drop.mul (show Box N⁻¹ N⁻¹ from ⟨by grind,Rat.le_refl⟩)
  have err := anchor_observe_full_error F allowed b v0 (C^4) η C interval tight full roomDenom
  rw [P.query_raw_score z W (fun _ => 1) i (D++[target]) M M0 room st σ] at sample
  simp only [Rat.mul_one,AnchorTags.raw_add_direct] at sample
  change Box (anchorSum (anchorNum (fun y => F y*b y) W)/N-pred) δ at sample
  have comb := (sample.add mean).add lost
  have split := anchor_numerator_split (fun y => F y*b y) W
  have e : anchorSum (anchorNum (fun y => F y*b y) W)/N-pred+(pred-1)+
      anchorSum (anchorNum (fun y => F y*b y) (fun z => !W z))*N⁻¹=
      anchorSum (fun y => F y*b y)/N-1 := by
    rw [split]
    simp only [Rat.div_def,Rat.add_mul]
    grind
  rw [e] at comb
  have out := err.add comb
  have eq :
      anchorObserve F allowed b-anchorSum (fun y => F y*b y)/N+
        (anchorSum (fun y => F y*b y)/N-1)=anchorObserve F allowed b-1 := by grind
  rw [eq] at out
  exact out

end BHPT.AtomPrep.PinMerge
