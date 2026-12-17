module
public import BHPT.PathPScalarAdmit

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPanel CPrecharge TerminalMoments
variable {c d k : Nat} (U : Orders c d k)

def p2Cutoff (C j : Nat) :=
  U.threshold+U.dPriceFloor U.dEdgeTick+U.dCanonicalCutoff U.dCardTick+
  U.eStaticHeights C j+4096*(U.v*U.w)+32*(U.v*U.v)+8*U.finishInv+
  natCeil (8/U.eShapeTick)+natCeil (64*U.ePoolInv/U.ePoolTick)+
  (natCeil (2/U.rawCTick))^2+natCeil (200/U.rawCTick)+16

structure P2Bounds (b : Nat) (C j : Nat) : Prop where
  order : U.threshold≤b
  dPrice : U.dPriceFloor U.dEdgeTick≤b
  dHost : U.dCanonicalCutoff U.dCardTick≤hostOrder b
  eHost : U.EAdmitClock b C j
  finish : 8*U.finishInv≤hostOrder b
  root : (oddRadius (hostOrder b):Rat)≤U.rawCTick*(hostOrder b:Rat)
  raw : 200≤U.rawCTick*(hostOrder b:Rat)

theorem p2Cutoff_valid {b C j : Nat} (large : U.p2Cutoff C j≤b) :
    U.P2Bounds b C j := by
  let N := hostOrder b
  have bN : b≤N := by unfold N hostOrder;omega
  have e16 : 16≤b := by unfold p2Cutoff at large;omega
  have N0 : 0<N := by omega
  let a := natCeil (8/U.eShapeTick)
  let q := natCeil (64*U.ePoolInv/U.ePoolTick)
  let R := natCeil (2/U.rawCTick)
  let G := natCeil (200/U.rawCTick)
  have h (x : Nat)
      (p : x≤U.threshold+U.dPriceFloor U.dEdgeTick+U.dCanonicalCutoff U.dCardTick+
        U.eStaticHeights C j+4096*(U.v*U.w)+32*(U.v*U.v)+8*U.finishInv+a+q+R^2+G+16) : x≤b :=
    Nat.le_trans p large
  have eB := Nat.le_trans (h (U.eStaticHeights C j) (by omega)) bN
  have wide := Nat.le_trans (h (4096*(U.v*U.w)) (by omega)) bN
  have tilt := Nat.le_trans (h (32*(U.v*U.v)) (by omega)) bN
  have accuracy := Nat.le_trans (h (8*U.finishInv) (by omega)) bN
  have N1 : (1:Rat)≤(N:Rat) := Rat.natCast_le_natCast.mpr N0
  have N0' := Rat.natCast_nonneg (a:=N)
  have eR := Rat.natCast_le_natCast.mpr (Nat.le_trans (h a (by omega)) bN)
  have eP := Rat.natCast_le_natCast.mpr (Nat.le_trans (h q (by omega)) bN)
  have eC := Rat.natCast_le_natCast.mpr (Nat.le_trans (h G (by omega)) bN)
  have oR := (natCeil_between (8/U.eShapeTick) (Rat.mul_nonneg (by decide +kernel)
    (Rat.le_of_lt (Rat.inv_pos.mpr U.eShapeTick_pos)))).1
  have oP := (natCeil_between (64*U.ePoolInv/U.ePoolTick) (Rat.mul_nonneg
    (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt U.ePoolInv_pos))
    (Rat.le_of_lt (Rat.inv_pos.mpr U.ePoolTick_pos)))).1
  have oC := (natCeil_between (200/U.rawCTick) (Rat.mul_nonneg (by decide +kernel)
    (Rat.le_of_lt (Rat.inv_pos.mpr U.rawCTick_pos)))).1
  have r := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans oR eR) (Rat.le_of_lt U.eShapeTick_pos)
  have p := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans oP eP) (Rat.le_of_lt U.ePoolTick_pos)
  have c := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans oC eC) (Rat.le_of_lt U.rawCTick_pos)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt U.eShapeTick_pos)] at r
  rw [Rat.div_mul_cancel (Rat.ne_of_gt U.ePoolTick_pos)] at p
  rw [Rat.div_mul_cancel (Rat.ne_of_gt U.rawCTick_pos)] at c
  have r' := Rat.mul_le_mul_of_nonneg_right N1 (Rat.mul_nonneg N0' (Rat.le_of_lt U.eShapeTick_pos))
  have round : 8≤U.eShapeTick*(N:Rat)^2 := by
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
    grind only
  have rq : R*R≤N := by
    have v := Nat.le_trans (h (R^2) (by omega)) bN
    simpa only [Nat.pow_two] using v
  have root := odd_rate_cutoff U.rawCTick_pos rq
  exact ⟨h U.threshold (by omega),h (U.dPriceFloor U.dEdgeTick) (by omega),
    Nat.le_trans (h (U.dCanonicalCutoff U.dCardTick) (by omega)) bN,
    ⟨eB,wide,tilt,round,(by simpa only [Rat.mul_comm] using p)⟩,accuracy,root,
    (by simpa only [Rat.mul_comm] using c)⟩

end BHPT.PathCase.StageG.Orders
