module
public import BHPT.PhysicalPrimaryFloor

@[expose] public section

/-! Signed one-sided lower control of the original primary weights, with
the exact row variance p·w². No seat-by-seat independence is needed. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open Coins Nibble PinMerge AtomDecomposition BulkSnapshot
variable {g K v w c₀ : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p C τ : Rat} {good : D.Sound} {A Z : NativeAnchorState D v O E}
    {W : List (Fin g)} {tr : Trace v} {L M : Fin g→Nat}
    (cost : D.Costed w v M) (dom : D.Recrop U)

include cost dom in
theorem primary_priced (R : D.Expansion) (y : Fin v) (i x) :
    R.primaryWeight i x≤U.tariff [] i x := by
  apply dom.single cost R i .primary [] (fun _=>1) _ x
  intro a m
  let l := fun (i : Fin g) (_ : Fin (F i).order) => y
  let T := R.table l (fun _ _=>true) (fun _=>true) a
  have unit := DegreeLedger.sum_map_le (List.finRange T.free) (fun _ => 1)
    T.siteWeight (fun _ _ => Nat.le_add_right 1 _)
  rw [DegreeLedger.sum_map_const,Nat.one_mul,List.length_finRange] at unit
  exact Nat.le_trans (R.free_pos l (fun _ _=>true) (fun _=>true) a)
    (Nat.le_trans unit (D.allowance_actual R _ _ _ m))

include cost dom in
theorem primary_fit (R : D.Expansion) (y : Fin v)
    (price : U.RowPrice (U.tariff []) v v (5*K) (12*v)) :
    U.RowPrice R.primaryWeight v v (5*K) (12*v) := by
  have small := primary_priced cost dom R y
  refine ⟨price.unit_pos,?_,fun i x m=>Nat.le_trans (Nat.mul_le_mul_right _ (small i x))
    (price.peak i x m),?_⟩
  · intro i x m
    exact Nat.eq_zero_of_le_zero (Nat.le_trans (small i x) (Nat.le_of_eq (price.off i x m)))
  apply Nat.le_trans _ price.sum
  rw [mass,mass,Orientation.series_map,Orientation.series_map]
  exact DegreeLedger.sum_map_le _ _ _ (fun i _=> DegreeLedger.sum_map_le _ _ _
    (fun x _=>small i x))

def flipRaw (f : RawValue D v O E) : RawValue D v O E := fun Q i y=> -(f Q i y)

theorem flip_raw (N : NativeAnchorRun good p A W) (f : RawValue D v O E) (tr : Trace v) :
    rawResidual (flipRaw f) N tr = -(rawResidual f N tr) := by
  induction N generalizing tr with
  | finish => simp only [rawResidual,Rat.neg_zero]
  | draw Q i tail hk row next ih =>
    cases tr with
    | nil => simp only [rawResidual,Rat.neg_zero]
    | cons u U =>
      unfold rawResidual
      split
      · rename_i live
        rw [ih u live U]
        have m : rowMean row (flipRaw f Q i) = -rowMean row (f Q i) := by
          have b := reveal_average_scale (fixedRow row) [] (f Q i) (-1)
          simp only [Rat.neg_mul,Rat.one_mul] at b
          exact b
        rw [m]
        simp only [flipRaw]
        grind only
      exact Rat.neg_zero.symm

private theorem neg_price (p : Rat) (k : Nat) :
    p*((-(k:Rat))*(-(k:Rat)))=p*((k:Rat)*(k:Rat)) := by grind

private theorem host_square {m : Nat} (s : List Nat) (size : s.sum≤12*v*v)
    (peak : ∀ k∈s,k*v.log2^3≤m*v)
    (v0 : 0<v) (lv : 0<v.log2) (p0 : 0≤p) (rate : (v:Rat)*p≤(c₀:Rat)) :
    (s.map fun k : Nat => p*((-(k:Rat))*(-(k:Rat)))).sum ≤
      (v:Rat)*(v:Rat)*(pairCharge m c₀ 1/(v.log2:Rat)^3) := by
  let d := (v.log2:Rat)^3
  have h := rat_sum_map_le s (fun k : Nat => d*(p*((-(k:Rat))*(-(k:Rat)))))
    (fun k => ((m:Rat)*(c₀:Rat))*(k:Rat)) (fun k b => by
      rw [neg_price]
      have pay := Rat.natCast_le_natCast.mpr (peak k b)
      rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_pow] at pay
      have q := Rat.mul_le_mul_of_nonneg_right pay p0
      have w := Rat.mul_le_mul_of_nonneg_left rate (Rat.natCast_nonneg (a:=m))
      refine Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_right w (Rat.natCast_nonneg (a:=k)))
      have z := Rat.mul_le_mul_of_nonneg_right q (Rat.natCast_nonneg (a:=k))
      unfold d
      grind only)
  rw [rat_sum_map_scale,rat_sum_map_scale s (fun k : Nat => (k:Rat)),←PinColor.cast_sum_nat] at h
  have z := Rat.mul_nonneg (Rat.natCast_nonneg (a:=m)) (Rat.natCast_nonneg (a:=c₀))
  have t := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr size) z
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at t
  have d0 : 0<d := Rat.pow_pos (Rat.natCast_pos.mpr lv)
  apply Rat.le_of_mul_le_mul_right _ d0
  rw [Rat.mul_assoc ((v:Rat)*(v:Rat)),Rat.div_mul_cancel (Rat.ne_of_gt d0),Rat.mul_comm _ d]
  refine Rat.le_trans h (Rat.le_trans t ?_)
  have h' := Rat.mul_pos (Rat.natCast_pos.mpr v0) (Rat.natCast_pos.mpr v0)
  have h₁ := Rat.mul_nonneg z (Rat.le_of_lt h')
  have h₂ := Rat.mul_nonneg (Rat.natCast_nonneg (a:=m)) (Rat.le_of_lt h')
  unfold pairCharge
  grind only

theorem lower_host_tail {m : Nat} (N : NativeAnchorRun good p A W)
    (bal : A.cur.todoBalance W) (crop : D.Recrop U) (f : SourceWeight F)
    (price : U.RowPrice f v v m (12*v)) (τ0 : 0<τ)
    (p0 : 0≤p) (rate : (v:Rat)*p≤(c₀:Rat))
    (large : nativeSignedCutoff 4 τ (pairCharge m c₀ 1)≤v)
    (y : Fin v) :
    (2:Rat)^dyadicOrder v 4*N.mean (fun _ tr => indicator
      (decide ((v:Rat)*τ≤rawResidual (flipRaw (primaryHostValue f y)) N tr)))≤2 := by
  let j := dyadicScale v 4 τ τ0
  have v0 := Rat.natCast_pos.mpr price.unit_pos
  have vt := Rat.mul_pos v0 τ0
  let q := dyadicScale v 4 ((v:Rat)*τ) vt
  have scale : q.scale=j.scale/(v:Rat) := by
    simp only [q,j,dyadicScale,Rat.div_def,Rat.inv_mul_rev,Rat.mul_assoc]
  have room := native_signed_size_budget 4 τ _ τ0 (pair_charge_nonneg _ _ (by decide)) large
  have lv : 0<v.log2 := Nat.lt_of_lt_of_le (by decide : 0<16)
    (native_log_room _ _ _ _ large).1
  let z : PastValue D v O E := fun Q i=> (nextSourcePrice f Q i:Rat)
  have width (Q : NativeAnchorState D v O E) (i : Fin g) :
      z Q i*q.scale≤1/2 := by
    have pay := divide_price price.unit_pos (BulkPulse.charged_step crop price Q i)
      (by decide : (0:Rat)≤1)
    rw [Rat.natCast_pow] at pay
    have h : z Q i/(v:Rat)≤pairCharge m c₀ 1/(v.log2:Rat)^3 := by
      have d : 0<(v.log2:Rat)^3 := Rat.pow_pos (Rat.natCast_pos.mpr lv)
      apply Rat.le_of_mul_le_mul_right _ d
      rw [Rat.div_mul_cancel (Rat.ne_of_gt d)]
      have slack := Rat.mul_nonneg (Rat.natCast_nonneg (a:=m)) (Rat.natCast_nonneg (a:=c₀))
      unfold z pairCharge
      simp only [Rat.div_def] at *
      grind only
    rw [scale,show z Q i*(j.scale/(v:Rat)) = j.scale*(z Q i/(v:Rat)) by simp only [Rat.div_def]; grind]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h j.scale0) room.1
  have budget (tr : Trace v) :
      2*q.scale*q.scale*rawVariance (fixedHostVariance (fun Q i=> -z Q i) p) N tr ≤1/2 := by
    have u := N.actual_variance_price bal f (fun k:Nat=>p*((-(k:Rat))*(-(k:Rat)))) (fun k=>by
      rw [neg_price]
      exact Rat.mul_nonneg p0 (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)) tr
    have l := host_square (scheduledWeights D f W)
      (Nat.le_trans (BulkPulse.scheduled_total N bal crop f) price.sum)
      (BulkPulse.each_price crop price W) price.unit_pos lv p0 rate
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans u l)
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) q.scale0) q.scale0)) ?_
    rw [scale]
    have eq : 2*(j.scale/(v:Rat))*(j.scale/(v:Rat))*((v:Rat)*(v:Rat))=2*j.scale*j.scale := by
      have h := Rat.div_mul_cancel (a:=j.scale) (Rat.ne_of_gt v0)
      grind only
    rw [←Rat.mul_assoc,eq]
    exact room.2.1
  have neg : flipRaw (primaryHostValue (D:=D) (O:=O) (E:=E) f y) =
      fixedHostValue y (fun Q i=> -z Q i) := by
    funext Q i x
    simp only [flipRaw,primaryHostValue,fixedHostValue,givenHostWeight,z]
    split <;> simp
  rw [neg]
  have h := N.fixed_host_raw_tail q y (fun Q i=> -z Q i) z p0
    (fun Q i=> (show Box (z Q i) (z Q i) from
      ⟨by have t : 0≤z Q i := Rat.natCast_nonneg;grind,Rat.le_refl⟩).neg)
    width budget
  rw [show q.cost=(2:Rat)^dyadicOrder v 4 from dyadic_cost v 4 _ vt] at h
  exact h

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
