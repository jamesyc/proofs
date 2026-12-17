module
public import BHPT.AtomAnchorProbeCalibration

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g c : Nat}

theorem weighted_static_prediction (base b : Fin v→Rat) (live : Fin v→Bool) (C B : Rat)
    (v0 : 0<v) (bb : ∀ y,0≤base y ∧ base y≤C) (price : ∀ y,Box (b y) B) :
    Box (anchorSum (anchorNum (fun y => base y*b y) live)/(v:Rat)-
      anchorSum (fun y => base y*b y)/(v:Rat)) ((anchorReject live:Rat)*(C*B)/(v:Rat)) := by
  let F := fun y => base y*b y
  let N := (v:Rat)
  have i0 := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  have loss := (weighted_anchor_reject base live b C B bb price).mul
    (show Box N⁻¹ N⁻¹ from ⟨by grind,Rat.le_refl⟩)
  have e := anchor_numerator_split F live
  have eq : anchorSum (anchorNum F live)/N-anchorSum F/N=
      -(anchorSum (anchorNum F (fun y => !live y))*N⁻¹) := by
    simp only [Rat.div_def]
    rw [show anchorSum F*N⁻¹=(anchorSum (anchorNum F live)+anchorSum (anchorNum F (fun y => !live y)))*N⁻¹
      from congrArg (fun p => p*N⁻¹) e,Rat.add_mul]
    grind
  rw [eq]
  exact loss.neg

theorem NativeAnchorPaint.probe_augmented_legal (P : NativeAnchorPaint v g c)
    (W : Fin v→Bool) (i : Fin g) (L : List (Fin v)) (target y : Fin v) :
    P.queryLegal W i (L++[target]) y=(P.queryLegal W i L y && P.queryEdge target y) := by
  simp only [NativeAnchorPaint.queryLegal,List.all_append,List.all_cons,List.all_nil,Bool.and_true,Bool.and_assoc]

theorem NativeAnchorPaint.clipped_probe_observe (P : NativeAnchorPaint v g c)
    (st : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool)
    (W allowed : Fin v→Bool) (all : ∀ y,W y=true)
    (b : Fin v→Rat) (i : Fin g) (L : List (Fin v)) (short : L.length≤2)
    (target : Fin v) (color : Fin c) :
    anchorObserve ((P.tags st σ).raw i L) allowed (fun y => P.clippedProbe W b i L target y*P.probe color st σ i target y)=
    anchorObserve ((P.tags st σ).raw i L) allowed (fun y => b y*P.probe color st σ i target y) := by
  unfold anchorObserve
  congr 1
  funext y
  dsimp only
  by_cases legal : P.queryLegal W i (L++[target]) y=true
  · simp only [NativeAnchorPaint.clippedProbe,ite_eq_left (And.intro short legal)]
  · have clip : P.clippedProbe W b i L target y=0 :=
      ite_eq_right (fun h => legal h.2)
    rw [clip,Rat.zero_mul,Rat.mul_zero]
    have bad : P.queryLegal W i (L++[target]) y=false := by cases h : P.queryLegal W i (L++[target]) y <;> simp_all
    rw [P.probe_augmented_legal] at bad
    cases h : P.queryLegal W i L y
    · have off := P.forbidden_query_zero st σ i L y W h (all y)
      simp only [anchorMeasure,anchorNum,off,ite_self,Rat.zero_mul]
    · have e : P.queryEdge target y=false := by simpa only [h,Bool.true_and] using bad
      simp only [NativeAnchorPaint.probe,e,Bool.false_eq_true,ite_false,Rat.mul_zero]

/-- The measured, properly separated heterogeneous product now
gives the signed average against the actual new-anchor row. The
ideal is computed from deterministic base weights, and all losses
are measured row/guard exclusions rather than guessed means. -/
theorem NativeAnchorPaint.prepared_probe_average (P : NativeAnchorPaint v g c)
    (B : NativeBank v g) (n : Nat) (s : Rat) (z target : Fin v) (color : Fin c)
    (W allowed : Fin v→Bool) (all : ∀ y,W y=true) (b : Fin v→Rat) (i : Fin g)
    (L : List (Fin v)) (two : L.length≤2) (M : Rat) (M0 : 0≤M)
    (room : ∀ y,Box (P.withInverseDensities.queryCoeff
      (fun u => P.withInverseDensities.clippedProbe W b i L target u*P.withInverseDensities.probeScale color target u) i L y) M)
    (vac : ∀ u,(P.stock u).idealVacant=nativeDyadicVacancy B n s u)
    (prot : ∀ u,(P.stock u).protMass=1-s)
    (slotPos : ∀ y,P.queryLegal W i (L++[target]) y=true→0<(P.stock (guestSlotPort i y)).wanted P.slotColor)
    (edgePos : ∀ y,P.queryLegal W i (L++[target]) y=true→∀ x∈L,∀ e : x≠y,
      0<(P.stock (physicalPort (Edge.ofDistinct x y e))).wanted P.directColor)
    (special : ∀ y,P.queryLegal W i (L++[target]) y=true→∀ e : target≠y,
      0<(P.stock (physicalPort (Edge.ofDistinct target y e))).wanted color)
    (st : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool)
    (C Mβ M0b η δ : Rat) (bounded : (P.withInverseDensities.tags st σ).Bounded C)
    (bBound : ∀ y,Box (b y) Mβ) (cut : ∀ y,Box (b y*P.withInverseDensities.probe color st σ i target y) M0b)
    (full : Box (anchorSum ((P.withInverseDensities.tags st σ).raw i L)-(v:Rat)) (η*(v:Rat)))
    (roomDenom : η*(v:Rat)+(anchorReject allowed:Rat)*C^4≤(v:Rat)/2)
    (sample : let Q := P.withInverseDensities
      let J := Q.probeForecast z target color W (Q.clippedProbe W b i L target) i L M M0 room
      Box (scoreOf (J.colorRows P.stock st) σ-J.predictedTaggedMass B n P.stock (allNativePorts v g) (fun _ => s)) δ) :
    let Q := P.withInverseDensities
    let N := (v:Rat)
    Box (anchorObserve ((Q.tags st σ).raw i L) allowed (fun y => b y*Q.probe color st σ i target y)-
      anchorSum (fun y => P.base y*b y)/N)
      ((η*M0b+2*((anchorReject allowed:Rat)*C^4)*M0b/N)+
        (δ+(anchorReject (P.queryLegal W i (L++[target])):Rat)*(C*Mβ)/N)) := by
  let Q := P.withInverseDensities
  let b' := Q.clippedProbe W b i L target
  let J := Q.probeForecast z target color W b' i L M M0 room
  let pred := J.predictedTaggedMass B n P.stock (allNativePorts v g) (fun _ => s)
  let ideal := anchorSum (fun y => P.base y*b y)/(v:Rat)
  let loss := (anchorReject (P.queryLegal W i (L++[target])):Rat)*(C*Mβ)/(v:Rat)
  have val := P.heterogeneous_mean B n s z target color W b' i L M M0 room vac prot slotPos edgePos special
  change pred=anchorSum (anchorNum (fun y => P.base y*b' y) (P.queryLegal W i (L++[target])))/(v:Rat) at val
  have same : anchorNum (fun y => P.base y*b' y) (P.queryLegal W i (L++[target]))=
      anchorNum (fun y => P.base y*b y) (P.queryLegal W i (L++[target])) := by
    funext y
    by_cases legal : P.queryLegal W i (L++[target]) y=true
    · have f : Q.queryLegal W i (L++[target]) y=true := legal
      simp only [anchorNum,legal,ite_true,b',NativeAnchorPaint.clippedProbe,ite_eq_left (And.intro two f)]
    · unfold anchorNum
      rw [ite_eq_right legal,ite_eq_right legal]
  rw [same] at val
  have v0 : 0<v := Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt
  have m : Box (pred-ideal) loss := by
    rw [val]
    exact weighted_static_prediction P.base b (P.queryLegal W i (L++[target])) C Mβ v0 bounded.base bBound
  have clipped : ∀ y,Box (b' y*Q.probe color st σ i target y) M0b := by
    intro y
    unfold b' NativeAnchorPaint.clippedProbe
    split
    · exact cut y
    · rw [Rat.zero_mul]
      have h := cut y
      have lo := h.1
      have hi := h.2
      have n : 0≤M0b := by grind
      exact ⟨by grind,n⟩
  have fullObs := Q.new_normal_average z target color W allowed b' i L M M0 room st σ
    C M0b η pred ideal δ loss bounded two clipped full roomDenom sample m
  rw [Q.clipped_probe_observe st σ W allowed all b i L two target color] at fullObs
  have w : anchorReject W=0 := by
    have e : W=fun _ => true := funext all
    simp [e,anchorReject]
  simp only [w,Rat.natCast_ofNat,Rat.div_def,Rat.zero_mul,Rat.add_zero] at fullObs ⊢
  exact fullObs

end BHPT.AtomPrep.PinMerge

namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun

open PinMerge
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat}

theorem row_mean_is_native_observation {A : NativeAnchorState D v O E} {i hk}
    (R : A.cur.AnchorRow i hk p) (f : Fin v→Rat) :
    rowMean R f=anchorObserve (R.tags.raw i ((A.cur.A i).2.directLabels hk))
      (A.cur.S.allowed i ((A.cur.A i).2.predecessorGuard hk) ((A.cur.A i).2.earlierLabels hk)
        ((A.cur.A i).2.directLabels hk)) f := rfl

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
