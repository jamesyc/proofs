module
public import BHPT.SmallCoreNativeLowNumbers

@[expose] public section

namespace BHPT.SmallCore.Regular.Paper

def lowDensity (R I : Nat) :=
  max (ordinaryGeometryDen (64*I))
    (max (2*slotDen I) (max 1000000 (max (4*(2*lowDen R*1000000)) (2*(10*lowDen R*lowDen R)))))

def lowOrder (R I : Nat) :=
  max (2*lowDen R)
    (max (ordinaryGeometryDen (64*I)) (max (2*slotDen I) (max (10^37*(64*I)) 1000000000)))

namespace LowCuts
variable {R I e n : Nat}

theorem eGeometry (s : lowDensity R I≤e) : ordinaryGeometryDen (64*I)≤e :=
  Nat.le_trans (Nat.le_max_left ..) s
theorem eSlot (s : lowDensity R I≤e) : 2*slotDen I≤e :=
  Nat.le_trans (Nat.le_max_left ..) (Nat.le_trans (Nat.le_max_right ..) s)
theorem eSmall (s : lowDensity R I≤e) : 1000000≤e :=
  Nat.le_trans (Nat.le_max_left ..) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_right ..) s))
theorem eBusy (s : lowDensity R I≤e) : 4*(2*lowDen R*1000000)≤e :=
  Nat.le_trans (Nat.le_max_left ..) (Nat.le_trans (Nat.le_max_right ..)
    (Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_right ..) s)))
theorem eHigh (s : lowDensity R I≤e) : 2*(10*lowDen R*lowDen R)≤e :=
  Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_right ..)
    (Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_right ..) s)))
theorem nCut (s : lowOrder R I≤n) : 2*lowDen R≤n :=
  Nat.le_trans (Nat.le_max_left ..) s
theorem nGeometry (s : lowOrder R I≤n) : ordinaryGeometryDen (64*I)≤n :=
  Nat.le_trans (Nat.le_max_left ..) (Nat.le_trans (Nat.le_max_right ..) s)
theorem nSlot (s : lowOrder R I≤n) : 2*slotDen I≤n :=
  Nat.le_trans (Nat.le_max_left ..) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_right ..) s))
theorem nBig (s : lowOrder R I≤n) : 10^37*(64*I)≤n :=
  Nat.le_trans (Nat.le_max_left ..) (Nat.le_trans (Nat.le_max_right ..)
    (Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_right ..) s)))
theorem nSmall (s : lowOrder R I≤n) : 1000000000≤n :=
  Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_right ..)
    (Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_right ..) s)))
end LowCuts

end BHPT.SmallCore.Regular.Paper

namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native SafePairs.Native.NativeChoice HighPivotPlacement SlotJoin Paper
variable {F : Family g} {n spare I T e : Nat} {U : RawLedger F n spare (n/(2*I)) T (gap e)}
variable {D : List (Fin U.count)} {G : Family (m+1)} {R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool}
  (Z : Layout G (sort_family U.regular) D n R δ β p qual)

theorem fringe_count_exact :
    Z.fringeLabels.length=Z.chosen.donors.flatten.length+Z.roster.debris.length+
      ((excluded (sort_family U.regular) m D).length+p) := by
  simp only [fringeLabels,activeFringe,List.length_append,List.length_map,List.length_finRange]
  omega

theorem fringe_thin_low (beta : β≤1/3000) : 1000*Z.fringeLabels.length≤n := by
  have fringe := Z.fringe
  rw [←Z.fringe_count_exact] at fringe
  have c : 3*β≤1/1000 := by grind
  have r := Rat.le_trans fringe (Rat.mul_le_mul_of_nonneg_right c Rat.natCast_nonneg)
  apply Rat.natCast_le_natCast.mp
  push_cast
  grind

theorem native_high_lower (k : Nat) (k0 : 0<k) (beta : gap k≤β) :
    n≤(10*k)*min Z.highDonor₀.length Z.highDonor₁.length := by
  have donor := Z.chosen.low
  have left : (Z.chosen.donors.flatten.length:Rat)/10≤(Z.highDonor₀.length:Rat) := by
    simpa only [highDonor₀,List.length_map] using Z.bank.high₁.1
  have right : (Z.chosen.donors.flatten.length:Rat)/10≤(Z.highDonor₁.length:Rat) := by
    simpa only [highDonor₁,List.length_map] using Z.bank.high₂.1
  have kpos := Rat.natCast_pos.mpr k0
  have one : (k:Rat)*gap k=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt kpos)
  have q := Rat.mul_le_mul_of_nonneg_right beta (Rat.natCast_nonneg (a:=n))
  have lift := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans q donor) (Rat.le_of_lt kpos)
  rw [←Rat.mul_assoc,one,Rat.one_mul] at lift
  have bound (d : Nat) (h : (Z.chosen.donors.flatten.length:Rat)/10≤(d:Rat)) :
      n≤(10*k)*d := by
    have a : (Z.chosen.donors.flatten.length:Rat)≤10*(d:Rat) := by grind
    have b := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt kpos)
    apply Rat.natCast_le_natCast.mp
    push_cast
    grind
  rcases Nat.le_total Z.highDonor₀.length Z.highDonor₁.length with a|a
  · rw [Nat.min_eq_left a]; exact bound _ left
  · rw [Nat.min_eq_right a]; exact bound _ right

theorem regular_many_native (bigR : 100000≤R) (n0 : 0<n)
    (host : m+1+p=2*n+1) (thin : 1000*Z.fringeLabels.length≤n) :
    100000≤Z.l := by
  have r0 : 0<R := by omega
  have e := Z.regular_cover_count.trans host
  have sz := Z.block_labels_size (List.finRange Z.l)
  rw [List.length_finRange] at sz
  change Z.regLabels.length=Z.l*width n R at sz
  have low : n≤Z.l*width n R := by omega
  have base : R≤BlockClass.blockQ R := by
    have low := Nat.pow_le_pow_right r0 (by decide : 1≤2)
    rw [Nat.pow_one] at low
    exact Nat.le_trans low (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))
  have small := Nat.le_trans (Nat.mul_le_mul_right (width n R) base)
    (evenBlock_mul_le (BlockClass.blockQ R) n)
  change R*width n R≤n at small
  have wb : 0<width n R := Nat.pos_of_ne_zero (by
    intro zero
    rw [zero,Nat.mul_zero] at low
    omega)
  exact Nat.le_trans bigR (Nat.le_of_mul_le_mul_right (Nat.le_trans small low) wb)

end BHPT.SmallCore.Regular.Layout
