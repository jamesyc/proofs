module
public import BHPT.AtomBulkFinishTips

@[expose] public section

/-! # Replace the full selected-pin denominator without a signed bias

We first normalize by the true selected fibre, not by the number
allocated. The reference profile already contains the inflation,
so the relative normalization error costs at most one surplus.
Only then is the guard loss removed on its actual finite support.
-/

namespace BHPT.AtomPrep.PinMerge.BulkTip
open Coins Nibble PinColor Binary
variable {v g c : Nat} {P : BulkPaint v g c} {h : HubPlacement v g}

/-- A quota-relative change of denominator; the signed numerator is
controlled via the reference, not by assuming a sample upper bound. -/
theorem quota_ratio (w W A Q ζ e B : Rat) (p : 0<w) (low : w≤W)
    (high : w⁻¹*W≤1+2*ζ)
    (measured : Box (w⁻¹*A-(1+ζ)*Q) e) (target : Box Q B) :
    Box (W⁻¹*A-Q) (e+ζ*B) := by
  have pw := Rat.le_trans (Rat.le_of_lt p) low
  have z := Rat.le_of_lt (Rat.inv_pos.mpr p)
  have x := Rat.inv_mul_cancel w (Rat.ne_of_gt p)
  have y := Rat.inv_mul_cancel W (Rat.ne_of_gt (by grind : 0<W))
  have a := Rat.mul_le_mul_of_nonneg_left low z
  have δ : Box (1+ζ-w⁻¹*W) ζ := ⟨by grind,by grind⟩
  have feed := measured.add (δ.mul target)
  have m : 1≤w⁻¹*W := by grind
  have r : w⁻¹*A-(1+ζ)*Q+(1+ζ-w⁻¹*W)*Q=w⁻¹*W*(W⁻¹*A-Q) := by
    have aux : w⁻¹*W*(W⁻¹*A)=w⁻¹*A := by
      rw [←Rat.mul_assoc,show w⁻¹*W*W⁻¹=w⁻¹*(W⁻¹*W) by grind,y,Rat.mul_one]
    grind
  rw [r] at feed
  have unscale (X : Rat) (b : Box (w⁻¹*W*X) (e+ζ*B)) : X≤e+ζ*B := by
    by_cases q : 0≤X
    · have z := Rat.mul_le_mul_of_nonneg_right m q
      rw [Rat.one_mul] at z
      exact Rat.le_trans z b.2
    · have a := b.1; have c := b.2; grind
  have n := feed.neg
  rw [show -(w⁻¹*W*(W⁻¹*A-Q))=w⁻¹*W*(-(W⁻¹*A-Q)) by grind] at n
  have l := unscale _ n
  exact ⟨by grind,unscale _ feed⟩

variable (T : BulkTip P h) {H : List (HubPlacement v g)} (A : BulkHubOffer P H) (m : h∈H)

def aim : Rat := (v:Rat)⁻¹*anchorSum (fun y => T.weight y*A.profile h.site y)

def fixed (y : Fin v) : Rat :=
  T.weight y * (v:Rat)⁻¹ * A.profile h.site y

theorem aim_sum : T.aim A=anchorSum (T.fixed A) := by
  unfold aim fixed anchorSum
  rw [←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  grind

include m in
theorem target_eq :
    (h.pins:Rat)⁻¹*T.expected A=
      anchorSum (fun y => if h.site≠y ∧ A.mask h y=true then T.fixed A y else 0) := by
  unfold expected anchorSum
  rw [←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  have inv := Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (A.active h m)))
  unfold targetCredit
  split
  · unfold rosterBase fixed
    rw [show (h.pins:Rat)⁻¹*(T.weight y*(A.profile h.site y*(v:Rat)⁻¹*(h.pins:Rat)))=
      ((h.pins:Rat)⁻¹*(h.pins:Rat))*(T.weight y*(v:Rat)⁻¹*A.profile h.site y) by grind,
      inv,Rat.one_mul]
  · rw [Rat.mul_zero,Rat.mul_zero]

variable (F : Rat) (F0 : 0≤F) (profile : ∀ y,Box (A.profile h.site y) F)

include profile in
theorem fixed_bound (y : Fin v) :
    Box (T.fixed A y) (T.cap*(v:Rat)⁻¹*F) := by
  have z := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr A.order))
  have ve : Box (v:Rat)⁻¹ (v:Rat)⁻¹ := ⟨by grind,Rat.le_refl⟩
  exact ((T.base y).mul ve).mul (profile y)

include profile m F0 in
theorem target_bound : Box ((h.pins:Rat)⁻¹*T.expected A) (T.cap*F) := by
  rw [T.target_eq A m]
  let z := T.cap*(v:Rat)⁻¹*F
  have e : 0≤z := Rat.mul_nonneg (Rat.mul_nonneg T.cap0
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr A.order)))) F0
  have h₁ (y) (_ : y∈List.finRange v) :
      Box (if h.site≠y ∧ A.mask h y=true then T.fixed A y else 0) z := by
    split
    · exact T.fixed_bound A F profile y
    · exact ⟨by grind,e⟩
  have b := sum_box _ _ _ h₁
  have a := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr A.order))
  rw [rat_sum_const,List.length_finRange,show (v:Rat)*z=((v:Rat)*(v:Rat)⁻¹)*(T.cap*F)
    by unfold z; grind,a,Rat.one_mul] at b
  exact b

include profile m F0 in
theorem unguard (old : List (Edge v)) (sk : Fin g→List (Fin v)) (Z : List (Fin v))
    (r : Nat) (mask : A.mask=actualPinMask H old sk Z r) :
    Box ((h.pins:Rat)⁻¹*T.expected A - T.aim A)
      ((guardTargets H old sk Z r h).length*(T.cap*(v:Rat)⁻¹*F)) := by
  rw [T.aim_sum,T.target_eq A m]
  let u := actualPinMask H old sk Z r h
  have p : (fun y => if h.site≠y ∧ A.mask h y=true then T.fixed A y else 0)=
      anchorNum (T.fixed A) u := by
    funext y
    rw [mask]
    exact guard_credit_as_mask H old sk Z r (fun _ => T.fixed A) h y
  rw [p]
  let L := (List.finRange v).filter (fun y => !(u y))
  let B := T.cap*(v:Rat)⁻¹*F
  have b : 0≤B := Rat.mul_nonneg (Rat.mul_nonneg T.cap0
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr A.order)))) F0
  have sum := sum_box L (T.fixed A) (fun _ => B) (fun y _ => T.fixed_bound A F profile y)
  rw [rat_sum_const] at sum
  have s := anchor_numerator_split (T.fixed A) u
  have lost : anchorSum (anchorNum (T.fixed A) (fun y => !(u y)))=(L.map (T.fixed A)).sum := by
    unfold anchorSum anchorNum
    rw [←sum_filter_as_ite]
  rw [lost] at s
  have bnd : L.length≤(guardTargets H old sk Z r h).length := pin_reject_credit H old sk Z r h
  have t := sum.neg.weaken (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr bnd) b)
  rw [show anchorSum (anchorNum (T.fixed A) u)-anchorSum (T.fixed A)=
    -(L.map (T.fixed A)).sum by grind]
  exact t

/- Actual normalized signed feature in the hub draw versus the
unchopped ideal profile. All four error sources are stated. -/
include profile m F0 in
theorem normalize (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool)
    (σ : BulkTape v g c)
    (p ζ : Rat) (keep : P.keepRate=fun _ => p)
    (p0 : 0<p) (p1 : p≤1) (z : 0≤1+ζ) (scale : P.bank.scale=inflation p ζ)
    (old : List (Edge v)) (sk : Fin g→List (Fin v)) (Z : List (Fin v)) (r : Nat)
    (mask : A.mask=actualPinMask H old sk Z r)
    (δ e : Rat) (e0 : 0≤e)
    (receipt : (T.column (A.active h m)).Read P d k ω σ δ e)
    (quota : let W := P.bank.selectedHubCount P.rounds d k (rosterHubTest h) ω
      h.pins≤W ∧ (h.pins:Rat)⁻¹*(W:Rat)≤1+2*ζ) :
    let W := (nativeHubSelectedCopies P.bank P.rounds d k ω h).length
    Box ((W:Rat)⁻¹*T.realized d k ω σ - T.aim A)
      (((3*δ+T.cap*(T.arity:Rat)*(P.bank.scale*A.upper)*e)+
        (v:Rat)*(((h.pins:Rat)⁻¹*T.cap)*(1/((2^P.rounds:Nat):Rat)))+ζ*(T.cap*F))+
      (guardTargets H old sk Z r h).length*(T.cap*(v:Rat)⁻¹*F)) := by
  dsimp only
  rw [native_hub_selected_copies_length]
  have paid := T.sample (A.active h m) d k ω σ A m p ζ keep p0 p1 z scale δ e e0 receipt
  have replaced := quota_ratio _ _ _ _ _ _ _ (Rat.natCast_pos.mpr (A.active h m))
    (Rat.natCast_le_natCast.mpr quota.1) quota.2 paid (T.target_bound A m F F0 profile)
  have out := replaced.add (T.unguard A m F F0 profile old sk Z r mask)
  rw [show ∀ a b c : Rat,a-b+(b-c)=a-c by intros; grind] at out
  exact out

end BHPT.AtomPrep.PinMerge.BulkTip
