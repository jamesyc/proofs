module
public import BHPT.AtomBulkFinishShoreGuard

@[expose] public section

/-! # The two normalizing identities used for signed role tests
against the literal two-shore sample.  Only the active legal
short coefficients have to be bounded. -/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor
variable {v g c : Nat}

theorem NativeAnchorPaint.prepared_weighted_average_shore (P : NativeAnchorPaint v g c)
    (B : NativeBank v g) (n : Nat) (sA sB : Rat) (z : Fin v)
    (W : Fin g→List (Fin v)→Fin v→Bool) (b : Fin g→List (Fin v)→Fin v→Rat)
    (i : Fin g) (L : List (Fin v)) (all : ∀ y,W i L y=true) (two : L.length≤2)
    (M : Rat) (M0 : 0≤M) (room : ∀ y,Box
      (P.withInverseDensities.queryCoeff (P.withInverseDensities.shortInk W b i L) i L y) M)
    (vac : ∀ u,(P.stock u).idealVacant=nativeDyadicVacancyShore B n sA sB u)
    (prot : ∀ u,(P.stock u).protMass=1-shoreKeep sA sB u)
    (slotPos : ∀ y,P.queryLegal (W i L) i L y=true→0<(P.stock (guestSlotPort i y)).wanted P.slotColor)
    (edgePos : ∀ y,P.queryLegal (W i L) i L y=true→∀ x∈L,∀ e : x≠y,
      0<(P.stock (physicalPort (Edge.ofDistinct x y e))).wanted P.directColor)
    (st : BulkStatus v g) (σ : BulkTape v g c) (allowed : Fin v→Bool)
    (C Mβ η δ : Rat) (bounded : (P.withInverseDensities.tags st σ).Bounded C)
    (bBound : ∀ y,Box (b i L y) Mβ)
    (full : Box (anchorSum ((P.withInverseDensities.tags st σ).raw i L)-(v:Rat)) (η*(v:Rat)))
    (roomDenom : η*(v:Rat)+(anchorReject allowed:Rat)*C^4≤(v:Rat)/2)
    (sample : let Q := P.withInverseDensities
      let J := Q.queryForecast z (W i L) (Q.shortInk W b i L) i L M M0 room
      Box (scoreOf (J.colorRows P.stock st) σ-J.predictedTaggedMass B n P.stock (allNativePorts v g) (shoreKeep sA sB)) δ) :
    let Q := P.withInverseDensities
    let N := (v:Rat)
    Box (anchorObserve ((Q.tags st σ).raw i L) allowed (b i L)-
      anchorSum (fun y => P.base y*b i L y)/N)
      ((η*Mβ+2*((anchorReject allowed:Rat)*C^4)*Mβ/N)+
        (δ+(anchorReject (P.queryLegal (W i L) i L):Rat)*(C*Mβ)/N)) := by
  let Q := P.withInverseDensities
  let F := (Q.tags st σ).raw i L
  let J := Q.queryForecast z (W i L) (Q.shortInk W b i L) i L M M0 room
  have v0 := Nat.zero_lt_of_lt z.isLt
  have dyn := anchor_observe_full_error F allowed (b i L) v0 (C^4) η Mβ
    ((Q.tags st σ).raw_interval bounded i L two) bBound full roomDenom
  have ref := weighted_static_prediction P.base (b i L) (P.queryLegal (W i L) i L)
    C Mβ v0 bounded.base bBound
  have predicted := P.short_predicted_mean_shore W b z i L (by omega) M M0 room B n sA sB
    vac prot slotPos edgePos
  have actual : scoreOf (J.colorRows P.stock st) σ=anchorSum (fun u => F u*b i L u)/(v:Rat) := by
    refine (Q.short_raw_score W b z i L (by omega) M M0 room st σ).trans ?_
    have eq : anchorNum (fun u => F u*b i L u) (W i L)=fun u => F u*b i L u := by
      funext u
      rw [anchorNum,ite_eq_left (all u)]
    rw [show (Q.tags st σ).raw i L=F from rfl,eq]
  change Box (scoreOf (J.colorRows P.stock st) σ-J.predictedTaggedMass B n P.stock (allNativePorts v g) (shoreKeep sA sB)) δ at sample
  change J.predictedTaggedMass B n P.stock (allNativePorts v g) (shoreKeep sA sB)=_ at predicted
  rw [actual,predicted] at sample
  have add := dyn.add (sample.add ref)
  have chain (a b c d : Rat) : a-b+(b-c+(c-d))=a-d := by grind
  rw [chain] at add
  exact add


theorem NativeAnchorPaint.prepared_probe_average_shore (P : NativeAnchorPaint v g c)
    (B : NativeBank v g) (n : Nat) (sA sB : Rat) (z target : Fin v) (color : Fin c)
    (W allowed : Fin v→Bool) (all : ∀ y,W y=true) (b : Fin v→Rat) (i : Fin g)
    (L : List (Fin v)) (two : L.length≤2) (M : Rat) (M0 : 0≤M)
    (room : ∀ y,Box (P.withInverseDensities.queryCoeff
      (fun u => P.withInverseDensities.clippedProbe W b i L target u*P.withInverseDensities.probeScale color target u) i L y) M)
    (vac : ∀ u,(P.stock u).idealVacant=nativeDyadicVacancyShore B n sA sB u)
    (prot : ∀ u,(P.stock u).protMass=1-shoreKeep sA sB u)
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
      Box (scoreOf (J.colorRows P.stock st) σ-J.predictedTaggedMass B n P.stock (allNativePorts v g) (shoreKeep sA sB)) δ) :
    let Q := P.withInverseDensities
    let N := (v:Rat)
    Box (anchorObserve ((Q.tags st σ).raw i L) allowed (fun y => b y*Q.probe color st σ i target y)-
      anchorSum (fun y => P.base y*b y)/N)
      ((η*M0b+2*((anchorReject allowed:Rat)*C^4)*M0b/N)+
        (δ+(anchorReject (P.queryLegal W i (L++[target])):Rat)*(C*Mβ)/N)) := by
  let Q := P.withInverseDensities
  let b' := Q.clippedProbe W b i L target
  let J := Q.probeForecast z target color W b' i L M M0 room
  let pred := J.predictedTaggedMass B n P.stock (allNativePorts v g) (shoreKeep sA sB)
  let ideal := anchorSum (fun y => P.base y*b y)/(v:Rat)
  let loss := (anchorReject (P.queryLegal W i (L++[target])):Rat)*(C*Mβ)/(v:Rat)
  have val := P.heterogeneous_mean_shore B n sA sB z target color W b' i L M M0 room vac prot slotPos edgePos special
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
