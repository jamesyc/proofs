module
public import BHPT.TerminalPhysicalCompensator

@[expose] public section

/-! The two orientations at a true host edge use the strong, one-guest
source peak and the global mass. The factor 2p in the joint conditional
variance cancels the otherwise prohibitive number of guests. -/

namespace BHPT.AtomPrep.AtomDecomposition
open Decomp Nibble
variable {g K v w : Nat} {F : Family g} {U : AtomDecomposition F K}
    {L : Fin g→Nat}

theorem paired_source_price (cost : U.Costed w v L) (within : ∀ i,(F i).order≤v)
    (nh : U.NoHubPredecessor) (few : g≤2*v) (v0 : 0<v)
    (cap : U.NonhubCap (topCut w K v)) (thin : topCut w K v*logPower v≤v) :
    U.RowPrice (U.tariff []) v v (5*K) (12*v) := by
  have q := tariff_modest cost nh within []
  refine ⟨v0,q.none,?_,?_⟩
  · intro i x h
    have e := (guest_price cost within nh v0 cap thin i).peak i x h
    rwa [atOne,ite_eq_left rfl] at e
  have h := Nat.le_trans (mass_le q) (Nat.mul_le_mul_right _ few)
  simp only [List.length_nil,Nat.pow_zero,Nat.one_mul] at h
  rw [show 12=2*6 from rfl]
  exact Nat.le_trans h (Nat.le_of_eq (by ac_rfl))

end BHPT.AtomPrep.AtomDecomposition

namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open PinMerge Coins Nibble AtomDecomposition
variable {v g K n base B : Nat} {F : Family g} {U D : AtomDecomposition F K}
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p C τ : Rat} {good : D.Sound} {A : NativeAnchorState D v O E} {W : List (Fin g)}
    (N : NativeAnchorRun good p A W)
    {b : SourceWeight F}

def pairCharge (base B : Nat) (C : Rat) : Rat :=
  (base:Rat)*C + (base:Rat)*C*(24*(B:Rat)*C)

theorem pair_charge_nonneg (base B : Nat) (c0 : 0≤C) : 0≤pairCharge base B C :=
  have x := Rat.mul_nonneg (Rat.natCast_nonneg (a:=base)) c0
  Rat.add_nonneg x (Rat.mul_nonneg x
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) c0))

private theorem list_variance (s : List Nat) (size : s.sum≤12*v*v)
    (peak : ∀ k∈s,k*v.log2^3≤base*v)
    (v0 : 0<v) (lv : 0<v.log2) (c0 : 0≤C) (p0 : 0≤p) (rate : (v:Rat)*p≤(B:Rat)) :
    (s.map fun k : Nat => (2*p)*((C/(v:Rat)*(k:Rat))*(C/(v:Rat)*(k:Rat)))).sum ≤
      pairCharge base B C/(v.log2:Rat)^3 := by
  let x := fun k : Nat => C/(v:Rat)*(k:Rat)
  let d := (v.log2:Rat)^3
  have d0 : 0<d := Rat.pow_pos (Rat.natCast_pos.mpr lv)
  have c := ratio_nonneg c0 v0
  have p2 := Rat.mul_nonneg (by decide : (0:Rat)≤2) p0
  have z0 := Rat.mul_nonneg (Rat.natCast_nonneg (a:=base)) c0
  have sum : (s.map x).sum ≤ 12*(v:Rat)*C := by
    have h := divide_price v0 (show s.sum*1≤12*v*v by simpa only [Nat.mul_one] using size) c0
    unfold x
    rw [rat_sum_map_scale,←PinColor.cast_sum_nat,Rat.mul_comm]
    simpa only [Rat.natCast_ofNat,Rat.mul_one,Rat.natCast_mul] using h
  have cap : (2*p)*(s.map x).sum ≤ 24*(B:Rat)*C := by
    have z := Rat.mul_le_mul_of_nonneg_left sum p2
    have r := Rat.mul_le_mul_of_nonneg_right rate (Rat.mul_nonneg (by decide : (0:Rat)≤24) c0)
    grind
  have h := rat_sum_map_le s (fun k => d*((2*p)*(x k*x k)))
    (fun k => ((base:Rat)*C*(2*p))*x k) (fun k m => by
      have q := divide_price v0 (peak k m) c0
      rw [Rat.natCast_pow] at q
      have t := Rat.mul_le_mul_of_nonneg_right q
        (Rat.mul_nonneg p2 (Rat.mul_nonneg c (Rat.natCast_nonneg (a:=k))))
      unfold d x
      grind)
  rw [rat_sum_map_scale,rat_sum_map_scale s x,Rat.mul_assoc ((base:Rat)*C)] at h
  apply Rat.le_of_mul_le_mul_right _ d0
  rw [Rat.div_mul_cancel (Rat.ne_of_gt d0),Rat.mul_comm]
  refine Rat.le_trans h (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left cap z0) ?_)
  unfold pairCharge
  grind

private theorem normalize_variance (s : List Nat) (j : Rat) :
    2*(j/(v:Rat))*(j/(v:Rat))*
      (s.map fun k : Nat => (2*p)*((C*(k:Rat))*(C*(k:Rat)))).sum =
    2*j*j*(s.map fun k : Nat => (2*p)*((C/(v:Rat)*(k:Rat))*(C/(v:Rat)*(k:Rat)))).sum := by
  rw [←rat_sum_map_scale,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  simp only [Rat.div_def]
  grind

private theorem one_jump {k : Nat} (v0 : 0<v) (lv : 0<v.log2) (c0 : 0≤C)
    (peak : k*v.log2^3≤base*v) :
    C/(v:Rat)*(k:Rat) ≤ pairCharge base B C/(v.log2:Rat)^3 := by
  have h := divide_price v0 peak c0
  rw [Rat.natCast_pow,Rat.mul_comm (k:Rat)] at h
  have pos : 0<(v.log2:Rat)^3 := Rat.pow_pos (Rat.natCast_pos.mpr lv)
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  have z := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a:=base)) c0)
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤24) (Rat.natCast_nonneg (a:=B))) c0)
  unfold pairCharge
  grind

/-- Upper tail for a genuinely paired signal. The threshold is τv,
the cutoff depends on fixed parameters only, and the sum of squares
is paid once against the original, untrimmed tariffs. -/
theorem dyadic_two_host (bal : A.cur.todoBalance W) (dom : D.Recrop U)
    (price : U.RowPrice b v v base (12*v)) (c0 : 0≤C) (τ0 : 0<τ)
    (p0 : 0≤p) (rate : (v:Rat)*p≤(B:Rat))
    (large : nativeSignedCutoff 4 τ (pairCharge base B C)≤v)
    (x y : Fin v) (ne : x≠y) (f h : PastValue D v O E)
    (bf : ∀ Q i,0≤f Q i ∧ f Q i≤C*(nextSourcePrice b Q i:Rat))
    (bh : ∀ Q i,0≤h Q i ∧ h Q i≤C*(nextSourcePrice b Q i:Rat)) :
    (2:Rat)^dyadicOrder v 4*N.mean (fun _ tr => indicator
      (decide ((v:Rat)*τ≤rawResidual (twoHostValue x y f h) N tr)))≤2 := by
  let j := dyadicScale v 4 τ τ0
  have vt := Rat.mul_pos (Rat.natCast_pos.mpr price.unit_pos) τ0
  let q := dyadicScale v 4 ((v:Rat)*τ) vt
  have scale : q.scale=j.scale/(v:Rat) := by
    simp only [q,j,dyadicScale,Rat.div_def,Rat.inv_mul_rev,Rat.mul_assoc]
  have room := native_signed_size_budget 4 τ _ τ0 (pair_charge_nonneg _ _ c0) large
  have lv : 0<v.log2 := Nat.lt_of_lt_of_le (by decide : 0<16)
    (native_log_room _ _ _ _ large).1
  have width (Q : NativeAnchorState D v O E) (i : Fin g) :
      C*(nextSourcePrice b Q i:Rat)*q.scale≤1/2 := by
    rw [scale,show C*(nextSourcePrice b Q i:Rat)*(j.scale/(v:Rat)) =
      j.scale*(C/(v:Rat)*(nextSourcePrice b Q i:Rat)) by simp only [Rat.div_def];grind]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
      (one_jump price.unit_pos lv c0 (BulkPulse.charged_step dom price Q i)) j.scale0) room.1
  have ledger : 2*q.scale*q.scale*(((scheduledWeights D b W).map fun k : Nat =>
       (2*p)*((C*(k:Rat))*(C*(k:Rat)))).sum)≤1/2 := by
    rw [scale,normalize_variance]
    have h := list_variance (scheduledWeights D b W)
      (Nat.le_trans (BulkPulse.scheduled_total N bal dom b) price.sum)
      (BulkPulse.each_price dom price W) price.unit_pos lv c0 p0 rate
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) j.scale0) j.scale0)) room.2.1
  have h := N.paid_two_host_tail bal q x y ne f h b C c0 p0 bf bh width ledger
  rw [show q.cost=(2:Rat)^dyadicOrder v 4 from dyadic_cost v 4 _ vt] at h
  exact h

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
