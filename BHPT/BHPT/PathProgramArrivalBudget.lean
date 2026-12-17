module
public import BHPT.PathProgramPairDetRates
public import BHPT.PathCaseADegreeFinite

@[expose] public section

namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage Coins Nibble PathCase StageG PinMerge PinColor TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot FamilyAnchorState NativeAnchorRun

def pathDetSlope (H α C ρ L : Rat) :=
  8*L+4*(H*α)+2*(3+32*ρ⁻¹*H*α+2*α)+
    2*(3+8*L*(C+ρ⁻¹)^2)+2*(6+288*gateCost C α ρ)+96*(ρ⁻¹*α*C*C)

theorem path_det_slope_le {H α C ρ L ζ δ e π b u τ : Rat}
    (H0 : 0≤H) (α0 : 0≤α) (C0 : 0≤C) (ρ0 : 0<ρ) (L0 : 0≤L) (b0 : 0≤b)
    (z : ζ≤τ) (one : τ≤1) (d : δ≤τ) (l : e≤τ) (p : π≤τ) (c : b≤τ) (link : u≤τ) :
    PathOpening.priorPairDetRate ζ δ e π b u H α C ρ L≤pathDetSlope H α C ρ L*τ := by
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr ρ0)
  have Hα := Rat.mul_nonneg H0 α0
  have a := Rat.mul_le_mul_of_nonneg_right z (Rat.mul_nonneg (by decide : (0:Rat)≤8) L0)
  have c' := Rat.mul_le_mul_of_nonneg_left c (Rat.mul_nonneg (by decide : (0:Rat)≤4) Hα)
  have hc := Rat.mul_le_mul_of_nonneg_right (show 1+ζ≤2 by grind only)
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) b0) Hα)
  have db := Rat.mul_le_mul_of_nonneg_left d (by decide : (0:Rat)≤3)
  have p' := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left p (by decide : (0:Rat)≤2)) α0
  have fee := Rat.mul_le_mul_of_nonneg_left l
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤32) inv) H0) α0)
  have g := Rat.mul_le_mul_of_nonneg_left l
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤8) L0)
      (Rat.pow_nonneg (n:=2) (Rat.add_nonneg C0 inv)))
  have gate := Rat.mul_le_mul_of_nonneg_left l
    (Rat.mul_nonneg (by decide : (0:Rat)≤288)
      (Rat.mul_nonneg (Rat.mul_nonneg C0 α0) (Rat.pow_nonneg (n:=3) (Rat.add_nonneg C0 inv))))
  have gt := Rat.mul_le_mul_of_nonneg_left d (by decide : (0:Rat)≤6)
  have lk := Rat.mul_le_mul_of_nonneg_left link
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤96)
      inv) α0) C0) C0)
  unfold PathOpening.priorPairDetRate pathDetSlope oldToll gateToll gateCost
  grind only

def pathArrivalSlope (H α C ρ L : Rat) (charge : Nat) :=
  pathDetSlope H α C ρ L+2*(arrivalDriftRate charge (ρ⁻¹*α) C)+80*(ρ⁻¹*α)+4

theorem path_all_arrival_budget {v d w charge : Nat} {H α C ρ L τ β η ζ δ e π u b det : Rat}
    (v0 : 0<v) (H0 : 0≤H) (α0 : 0≤α) (C0 : 0≤C) (ρ0 : 0<ρ) (L0 : 0≤L) (b0 : 0≤b)
    (ζ1 : ζ≤τ) (τ1 : τ≤1) (d1 : δ≤τ) (e1 : e≤τ) (π1 : π≤τ) (u1 : u≤τ) (b1 : b≤τ)
    (row : (d:Rat)/(v:Rat)≤τ) (old : (w:Rat)⁻¹≤τ) (unit : (v:Rat)⁻¹≤τ) (mean : β≤τ)
    (small : det≤(v:Rat)^2*PathOpening.priorPairDetRate ζ δ e π b u H α C ρ L)
    (budget : pathArrivalSlope H α C ρ L charge*τ≤η) :
    det+((v:Rat)^2*τ+2*driftBill v d w charge (ρ⁻¹*α) C β)+
      (v:Rat)^2*(skeletonFee v w (ρ⁻¹*α)+τ+τ)+(v:Rat)^2*τ≤(v:Rat)^2*η := by
  let V := (v:Rat)
  have V0 := Rat.natCast_pos.mpr v0
  have p := Rat.pow_nonneg (n:=2) (Rat.le_of_lt V0)
  have A0 := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr ρ0)) α0
  have dr := path_drift_rate_bound (K:=charge) v0 A0 C0 row old mean
  have sk := path_skeleton_rate_bound v0 A0 unit old
  have cm := path_det_slope_le H0 α0 C0 ρ0 L0 b0 ζ1 τ1 d1 e1 π1 b1 u1
  have a := Rat.le_trans small (Rat.mul_le_mul_of_nonneg_left cm p)
  have b := Rat.mul_le_mul_of_nonneg_left dr (by decide : (0:Rat)≤2)
  have c := Rat.mul_le_mul_of_nonneg_left (rat_add_le (rat_add_le sk (Rat.le_refl (a:=τ))) (Rat.le_refl (a:=τ))) p
  have bill := Rat.mul_le_mul_of_nonneg_left budget p
  unfold pathArrivalSlope at bill
  grind only

namespace PathOpening
variable {g n c d h w K l k : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
   {U : Orders c d h} {ζ ε π τ : Rat} (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)

def pathBadCutoff (w K : Nat) (τ : Rat) := pathDegreeSparseCutoff (2*prepCoeff w K) 10 1 τ

theorem prior_bad_ratio (τ0 : 0<τ) (large : pathBadCutoff w K τ≤hostOrder n) :
    (A.J.badGuests.length:Rat)/(hostOrder n:Rat)≤τ := by
  have guest := A.J.few_bad (fun x=>A.incidence (.inl x))
  have thin := Nat.le_trans guest (Nat.mul_le_mul A.frame.guard.rare (Nat.le_trans (Nat.le_succ _) A.frame.guard.degree))
  rw [←Nat.pow_add,prepLevel,←Nat.add_mul,←Nat.two_mul] at thin
  have t := path_degree_sparse_fee _ _ (by decide : (0:Rat)≤1) τ0 large thin
  rw [Rat.mul_one] at t
  have vp : 0<(hostOrder n:Rat) := Rat.natCast_pos.mpr (Nat.succ_pos _ : 0<hostOrder n)
  apply Rat.le_of_mul_le_mul_right _ vp
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt vp)]

end PathOpening
end BHPT.AtomPrep.Parity
