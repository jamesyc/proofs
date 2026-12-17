module
public import BHPT.AtomTupleCounting
public import BHPT.AtomActualVariance

@[expose] public section

namespace BHPT.AtomPrep

open Coins Nibble
variable {v : Nat} {p : Rat}

def gridValues (m : Nat) (A : RevealStep v p) (f : Trace v→Fin v→Rat) : List Rat :=
  (shortHistories v m).flatMap fun h =>
    (List.finRange v).map fun x => f h x-revealAverage A h (f h)

theorem grid_value_mem {m : Nat} (A : RevealStep v p) (f : Trace v→Fin v→Rat)
    (h : Trace v) (x : Fin v) (small : h.length≤m) :
    f h x-revealAverage A h (f h)∈gridValues m A f :=
  List.mem_flatMap.mpr ⟨h,short_history_mem h small,List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩⟩

structure RationalWatch (v : Nat) (p : Rat) where
  reveal : RevealStep v p
  score : Trace v→Fin v→Rat

def sharedGridValues (m : Nat) (W : List (RationalWatch v p)) : List Rat :=
  W.flatMap fun r => gridValues m r.reveal r.score

/-- One integer grid clears every signed centered score at every
reachable history of bounded length, even though the scores and
their conditional means vary with that history. -/
theorem finite_shared_anchor_grid (m : Nat) (W : List (RationalWatch v p)) :
    ∃ k : Nat,0<k ∧ ∀ r∈W,∀ h : Trace v,∀ x : Fin v,h.length≤m→
      (cut k (r.score h x-revealAverage r.reveal h (r.score h)):Rat)=
        (k:Rat)*(r.score h x-revealAverage r.reveal h (r.score h)) := by
  obtain ⟨k,k0,cleared⟩ := finite_clear (sharedGridValues m W)
  refine ⟨k,k0,?_⟩
  intro r hr h x hm
  exact cleared _ (List.mem_flatMap.mpr ⟨r,hr,grid_value_mem r.reveal r.score h x hm⟩)

theorem cast_natAbs_upper (z : Int) (B : Rat) (b : Box (z:Rat) B) :
    (z.natAbs:Rat)≤B := by
  cases z with
  | ofNat n => exact b.2
  | negSucc n =>
    have eq : (Int.negSucc n:Rat)=-((n+1:Nat):Rat) := by
      rw [show Int.negSucc n=-((n+1:Nat):Int) by omega,Rat.intCast_neg,Rat.intCast_natCast]
    change ((n+1:Nat):Rat)≤B
    have q := b.1
    rw [eq] at q
    grind

/-- Use the kernel's real conditional score, not a stand-in bit,
as a stage of the predictable-variance proof. Outside the tabulated
horizon no score or variance is charged. -/
def rationalWatchStage (r : RationalWatch v p) (m k : Nat) (k0 : 0<k) (s : Rat) (s0 : 0≤s)
    (bound var : Trace v→Rat)
    (grid : ∀ h : Trace v,∀ x : Fin v,h.length≤m→
      (cut k (r.score h x-revealAverage r.reveal h (r.score h)):Rat)=
        (k:Rat)*(r.score h x-revealAverage r.reveal h (r.score h)))
    (jump : ∀ h x,h.length≤m→Box (r.score h x-revealAverage r.reveal h (r.score h)) (bound h))
    (step : ∀ h,h.length≤m→bound h*s≤1/2)
    (var0 : ∀ h,h.length≤m→0≤var h)
    (second : ∀ h,h.length≤m→
      let μ := revealAverage r.reveal h (r.score h)
      revealAverage r.reveal h (fun x => (r.score h x-μ)*(r.score h x-μ))≤var h) :
    AnchorStage v p (s/(k:Rat)) where
  reveal := r.reveal
  jump h x := if h.length≤m then cut k (r.score h x-revealAverage r.reveal h (r.score h)) else 0
  variance h := if h.length≤m then ((k:Rat)*(k:Rat))*var h else 0
  variance0 h := by
    by_cases w : h.length≤m
    · rw [ite_eq_left w]
      exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (var0 h w)
    · rw [ite_eq_right w]
      exact Rat.le_refl
  within h x := by
    by_cases w : h.length≤m
    · rw [ite_eq_left w]
      have b : Box (k:Rat) (k:Rat) := ⟨by have p : 0≤(k:Rat) := Rat.natCast_nonneg; grind,Rat.le_refl⟩
      have e := b.mul (jump h x w)
      rw [←grid h x w] at e
      have h' := cast_natAbs_upper _ _ e
      have kp := Rat.natCast_pos.mpr k0
      have t0 := Rat.mul_nonneg s0 (Rat.le_of_lt (Rat.inv_pos.mpr kp))
      have q := Rat.mul_le_mul_of_nonneg_right h' t0
      have same : ((k:Rat)*bound h)*(s/(k:Rat))=bound h*s := by
        have inv := Rat.mul_inv_cancel (k:Rat) (Rat.ne_of_gt kp)
        simp only [Rat.div_def]
        grind
      change ((cut k (r.score h x-revealAverage r.reveal h (r.score h))).natAbs:Rat)*(s/(k:Rat))≤
        ((k:Rat)*bound h)*(s/(k:Rat)) at q
      rw [same] at q
      exact Rat.le_trans q (step h w)
    · rw [ite_eq_right w]
      simp only [Int.natAbs_zero,Rat.natCast_ofNat,Rat.zero_mul]
      exact Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (by decide)))
  center h := by
    by_cases w : h.length≤m
    · simp only [ite_eq_left w,grid h _ w]
      change revealAverage r.reveal h (fun x => (k:Rat)*(r.score h x-revealAverage r.reveal h (r.score h)))=0
      rw [reveal_average_scale,reveal_center_exact,Rat.mul_zero]
    · simp only [ite_eq_right w,Rat.intCast_ofNat,Rat.mul_zero,anchorSum,rat_sum_const]
  second h := by
    by_cases w : h.length≤m
    · simp only [ite_eq_left w,grid h _ w]
      let μ := revealAverage r.reveal h (r.score h)
      have eq : (fun x => (k:Rat)*(r.score h x-μ)*((k:Rat)*(r.score h x-μ)))=
          (fun x => ((k:Rat)*(k:Rat))*((r.score h x-μ)*(r.score h x-μ))) := funext (fun _ => by grind)
      have eFull : (fun x => r.reveal.mass h x*((k:Rat)*(r.score h x-μ))*((k:Rat)*(r.score h x-μ))) =
          (fun x => r.reveal.mass h x*(((k:Rat)*(k:Rat))*((r.score h x-μ)*(r.score h x-μ)))) := by
        funext x
        rw [Rat.mul_assoc,congrFun eq x]
      change anchorSum (fun x => r.reveal.mass h x*((k:Rat)*(r.score h x-μ))*((k:Rat)*(r.score h x-μ)))≤_
      rw [eFull]
      change revealAverage r.reveal h (fun x => ((k:Rat)*(k:Rat))*((r.score h x-μ)*(r.score h x-μ)))≤_
      rw [reveal_average_scale]
      exact Rat.mul_le_mul_of_nonneg_left (second h w)
        (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
    · simp only [ite_eq_right w,Rat.intCast_ofNat,Rat.mul_zero,anchorSum,rat_sum_const]
      exact Rat.le_refl

end BHPT.AtomPrep
