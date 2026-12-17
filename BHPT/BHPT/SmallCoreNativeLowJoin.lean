module
public import BHPT.SmallCoreNativeLowRates

@[expose] public section

/-!
Choose all the low-vertex and busy cutoffs simultaneously.  Both phases
charge the same original edge total.  No separately chosen high-label,
low-forest, or slot supply premise is needed.
-/
namespace BHPT.SmallCore.Regular

theorem inverse_gap_decreases {a b : Nat} (ap : 0<a) (ord : a≤b) : gap b≤gap a := by
  have an := Rat.natCast_pos.mpr ap
  have bn := Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le ap ord)
  have h := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr ord)
    (Rat.le_of_lt (Rat.inv_pos.mpr bn))
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt bn)] at h
  apply Rat.le_of_mul_le_mul_left _ an
  unfold gap
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt an)]
  exact h

theorem SortedInput.count_pos {n m : Nat} {F : Family g}
    (s : SortedInput F n m) (n0 : 0<n) : 0<g := by
  have lower := s.lower
  have cap := series_le (fun i => (F i).size) (fun _ => n) s.bounded
  rw [series_const] at cap
  exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ _)
    (Nat.le_of_mul_le_mul_right (Nat.le_trans lower cap) n0)

namespace Paper

set_option exponentiation.threshold 500 in
theorem den_min {R : Nat} (Rp : 0<R) : 10^304≤lowDen R :=
  Nat.le_mul_of_pos_right _ (BlockClass.blockQ_pos Rp)

set_option exponentiation.threshold 500 in
theorem low_threshold_small {n R : Nat} (Rp : 0<R) :
    1000000*lowTh R n≤n := by
  have h : 1000000≤lowDen R := Nat.le_trans (by decide) (den_min Rp)
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.mul_div_le n _)

set_option exponentiation.threshold 500 in
theorem low_gap_small {R : Nat} (Rp : 0<R) :
    gap (lowDen R)≤farRate := inverse_gap_decreases (by decide) (Nat.le_trans (by decide) (den_min Rp))

theorem low_integral_budgets {n s o A L K : Nat} (nBig : 1000000000≤n)
    (small : 100*s≤n) (low : 1000000*K≤n) (high : 1000*L≤n)
    (count : 1000000*o≤4*n+1000000) (busy : 2*A<K*(lowBusy n+1))
    (pos : 0<K) :
    2*s+o+4*(2*s)+lowBusy n+(K+K)≤n ∧
    o+L+(2*A)/K+(K+K)+(K+K)+n/10000≤n/50 := by
  have cap : (2*A)/K<lowBusy n+1 := (Nat.div_lt_iff_lt_mul pos).mpr
    (by rw [Nat.mul_comm (lowBusy n+1)]; exact busy)
  unfold lowBusy at cap ⊢
  omega

end Paper

namespace Layout
open SafePairs SafePairs.Native SafePairs.Native.NativeChoice HighPivotPlacement SlotJoin Paper
variable {F : Family g} {n spare I T e : Nat} {U : RawLedger F n spare (n/(2*I)) T (gap e)}
variable {D : List (Fin U.count)} {G : Family (m+1)} {R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool}
  {Z : Layout G (sort_family U.regular) D n R δ β p qual}
  {lo : ∀ e,0≤Z.terminalBase e} {hi : ∀ e,Z.terminalBase e≤1}
  (C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice)
  {H : Graph (m+1+p)} (B : PhysicalOrdinaryInput U H)
  {E : List (Edge (m+1+p))}

set_option exponentiation.threshold 500 in
set_option maxHeartbeats 1400000 in
theorem native_low_compatible
    (input : SortedInput (sort_family U.regular) n m)
    (registered : U.giantNames⊆D)
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (available : H.edges⊆(debitForest Z.hostGraph (Z.internalDebits++E)).edges)
    (rowEnds : ∀ d∈H.edges,d.low∈Z.exceptionalLabels ∧ d.high∈Z.exceptionalLabels)
    (I0 : 0<I) (ss : 100*spare≤n) (bigR : 100000≤R) (host : m+1+p=2*n+1)
    (betaLo : farRate≤β) (betaHi : β≤1/3000)
    (density : lowDensity R I≤e) (order : lowOrder R I≤n) :
    Nonempty (Z.NativeLowPhases C B (lowTh R n) (lowTh R n) (lowTh R n) E Z.exceptionalLabels) := by
  have R0 : 0<R := by omega
  have k0 : 0<lowDen R := Nat.mul_pos (Nat.pow_pos (by decide)) (BlockClass.blockQ_pos R0)
  have large := LowCuts.nCut order
  have nBig := LowCuts.nSmall order
  have n0 : 0<n := by omega
  have e0 : 0<e := Nat.lt_of_lt_of_le (by decide) (LowCuts.eSmall density)
  have pos : 0<lowTh R n := Nat.div_pos (by omega) k0
  have massU := U.unrestricted_budget_nat e0
  have busy := global_busy_rate k0 large (LowCuts.eBusy density) massU
  have high := global_high_rate k0 (LowCuts.eHigh density) massU
    (Z.native_high_lower (lowDen R) k0 (Rat.le_trans (low_gap_small R0) betaLo))
  have fringe := Z.fringe_thin_low betaHi
  have reg := Z.regular_cover_count.trans host
  have many := Z.regular_many_native bigR n0 host fringe
  have passiveSmall := U.passive_stock_scale n0 e0 1000000 (LowCuts.eSmall density) (by omega)
  have highSmall : 1000*Z.highLabels.length≤n := by
    have h := Z.special_palettes.length_eq
    simp only [highLabels,List.length_append] at h ⊢
    omega
  have ordCount := (U.ordinary_count n0).2
  have count : 1000000*U.ordinaryCount≤4*n+1000000 := by omega
  have gb : 2*mass (Regular.marked U.marked) (Regular.sizes U.regular)<lowTh R n*(lowBusy n+1) := by
    rw [U.unrestricted_mass] at busy
    unfold lowTh
    omega
  have ob : 2*totalEdges U.ordinary<lowTh R n*(lowBusy n+1) := by
    rw [U.unrestricted_mass] at busy
    unfold lowTh
    omega
  have room := low_integral_budgets nBig ss (low_threshold_small R0) highSmall count ob pos
  exact native_low_phases C B _ _ _ E Z.exceptionalLabels input ⟨0,input.count_pos n0⟩
    registered run available rowEnds (fun _ h => h) n0 (by omega)
    I0 (LowCuts.eGeometry density) (LowCuts.nGeometry order) (LowCuts.nBig order)
    (LowCuts.eSlot density) (LowCuts.nSlot order) pos (by omega) pos many host (by omega)
    high (lowBusy n) gb room.1 room.2

end Layout
end BHPT.SmallCore.Regular
