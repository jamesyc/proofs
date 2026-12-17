module
public import BHPT.AtomBulkFinishWriter
public import BHPT.AtomAnchorProbeMenu

@[expose] public section

/-! # One varying ordinary primary, without an extra edge tag

Only the genuine static inventory enters this prediction. The
mask used by the paid run is consumed once at normalization.
The active coefficient may be signed and may vanish off a
predetermined list of allowed primary labels.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor
variable {v g c : Nat}

theorem NativeAnchorPaint.prepared_weighted_average (P : NativeAnchorPaint v g c)
    (B : NativeBank v g) (n : Nat) (s : Rat) (z : Fin v)
    (W : Fin g→List (Fin v)→Fin v→Bool) (b : Fin g→List (Fin v)→Fin v→Rat)
    (i : Fin g) (L : List (Fin v)) (all : ∀ y,W i L y=true) (two : L.length≤2)
    (M : Rat) (M0 : 0≤M) (room : ∀ y,Box
      (P.withInverseDensities.queryCoeff (P.withInverseDensities.shortInk W b i L) i L y) M)
    (vac : ∀ u,(P.stock u).idealVacant=nativeDyadicVacancy B n s u)
    (prot : ∀ u,(P.stock u).protMass=1-s)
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
      Box (scoreOf (J.colorRows P.stock st) σ-J.predictedTaggedMass B n P.stock (allNativePorts v g) (fun _ => s)) δ) :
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
  have predicted := P.short_predicted_mean W b z i L (by omega) M M0 room B n s
    vac prot slotPos edgePos
  have actual : scoreOf (J.colorRows P.stock st) σ=anchorSum (fun u => F u*b i L u)/(v:Rat) := by
    refine (Q.short_raw_score W b z i L (by omega) M M0 room st σ).trans ?_
    have eq : anchorNum (fun u => F u*b i L u) (W i L)=fun u => F u*b i L u := by
      funext u
      rw [anchorNum,ite_eq_left (all u)]
    rw [show (Q.tags st σ).raw i L=F from rfl,eq]
  change Box (scoreOf (J.colorRows P.stock st) σ-J.predictedTaggedMass B n P.stock (allNativePorts v g) (fun _ => s)) δ at sample
  change J.predictedTaggedMass B n P.stock (allNativePorts v g) (fun _ => s)=_ at predicted
  rw [actual,predicted] at sample
  have add := dyn.add (sample.add ref)
  have chain (a b c d : Rat) : a-b+(b-c+(c-d))=a-d := by grind
  rw [chain] at add
  exact add

end BHPT.AtomPrep.PinMerge
