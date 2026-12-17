module
public import BHPT.PhysicalActiveFloor
public import BHPT.PathCaseAWorkingDebt
public import BHPT.PathCaseADegreeFinite

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble AtomDecomposition

theorem path_source_debt_finite (v g w b C j : Nat) (F₀ M a : Rat)
    (few : g≤2*v) (w0 : 0<w) (F0 : 0≤F₀) (M0 : 0≤M) (a0 : 0<a)
    (scale : 1600*F₀/a≤(w:Rat))
    (bad : b≤2^(C*(v.log2.log2+1)^j))
    (cut : pathDegreeSparseCutoff C j (F₀+M) (a/800)≤v) :
    Scaffold.sourceDebtAt v g w b F₀ M≤(a/400)*((v:Rat)*(v:Rat)) := by
  let N : Rat := v
  have n0 : 0≤N := Rat.natCast_nonneg
  have wp := Rat.natCast_pos.mpr w0
  have h := Rat.mul_le_mul_of_nonneg_right scale (Rat.le_of_lt a0)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt a0)] at h
  have b₀ : F₀/(w:Rat)≤a/1600 := by
    apply Rat.le_of_mul_le_mul_right _ wp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt wp)]
    have b := Rat.mul_le_mul_of_nonneg_right h
      (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<1600)))
    have one := Rat.mul_inv_cancel (1600:Rat) (by decide)
    simp only [Rat.div_def];grind only
  have err0 := Rat.mul_nonneg (Rat.mul_nonneg F0 n0) (Rat.le_of_lt (Rat.inv_pos.mpr wp))
  have g' := Rat.natCast_le_natCast.mpr few
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at g'
  have g₀ := Rat.mul_le_mul_of_nonneg_right g' err0
  have a' := Rat.mul_le_mul_of_nonneg_left b₀ (Rat.mul_nonneg (by decide : (0:Rat)≤2)
    (Rat.mul_nonneg n0 n0))
  have ap := Rat.mul_pos a0 (Rat.inv_pos.mpr (by decide : (0:Rat)<800))
  have bad₀ := path_degree_sparse_fee C j (Rat.add_nonneg F0 M0) ap cut bad
  have bad₁ := Rat.mul_le_mul_of_nonneg_right bad₀ n0
  change (g:Rat)*(F₀*N/(w:Rat))+(b:Rat)*N*(F₀+M)≤(a/400)*(N*N)
  simp only [Rat.div_def] at g₀ a' bad₁ ⊢
  grind only

theorem path_source_primary_paint_finite (v m C j : Nat) (κ δ e a : Rat)
    (a0 : 0<a) (k0 : 0≤κ)
    (smallPaint : 3*δ+2*κ^2*e≤a/800)
    (dark : m≤2^(C*(v.log2.log2+1)^j))
    (cut : pathDegreeSparseCutoff C j κ (a/800)≤v) :
    Expansion.primaryPaintFee v m κ δ e≤(a/400)*((v:Rat)*(v:Rat)) := by
  have p : 0≤(v:Rat) := Rat.natCast_nonneg
  have e' := Rat.mul_le_mul_of_nonneg_left smallPaint (Rat.mul_nonneg p p)
  have ap := Rat.mul_pos a0 (Rat.inv_pos.mpr (by decide : (0:Rat)<800))
  have m' := Rat.mul_le_mul_of_nonneg_right (path_degree_sparse_fee C j k0 ap cut dark) p
  unfold Expansion.primaryPaintFee
  rw [Rat.pow_succ,Rat.pow_one]
  simp only [Rat.div_def] at e' m' ⊢
  grind only

end BHPT.AtomPrep.PinMerge

namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun

open Coins Nibble PinMerge

theorem path_active_fee_finite (v d w c₀ reject : Nat)
    (C η τ a b : Rat) (v0 : 0<v) (C0 : 0≤C)
    (rows : (d:Rat)*C^4≤η*(v:Rat)) (stops : (reject:Rat)≤b*(v:Rat)*(v:Rat))
    (fees : (24*(c₀:Rat)+48*C*C*(3*C+1))*η+
      (10*C^4/(16*(w:Rat)))+C^4*b+2*τ≤a/400) :
    activeFee v d w c₀ reject C η τ≤(a/400)*((v:Rat)*(v:Rat)) := by
  let N : Rat := v
  have hp : 0<N := Rat.natCast_pos.mpr v0
  have p := Rat.le_of_lt hp
  have pow0 : 0≤C^4 := Rat.pow_nonneg C0
  have sd : rowLoss v d C η≤2*η*N := by unfold rowLoss; change _≤_ at rows;grind only
  have s := Rat.mul_le_mul_of_nonneg_left sd (Rat.mul_nonneg (by decide : (0:Rat)≤12) p)
  have s' := Rat.mul_le_mul_of_nonneg_right s (Rat.natCast_nonneg (a:=c₀))
  have dir := Rat.mul_le_mul_of_nonneg_right rows
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) C0) (Rat.le_of_lt (Rat.inv_pos.mpr hp)))
  have on := Rat.mul_inv_cancel N (Rat.ne_of_gt hp)
  have dh : directLoss v d C η≤η*(3*C+1) := by
    unfold directLoss
    simp only [Rat.div_def]
    change _*(2*C*N⁻¹)≤η*N*(2*C*N⁻¹) at dir
    have e : η*N*(2*C*N⁻¹)=η*(2*C)*(N*N⁻¹) := by grind only
    rw [e,on,Rat.mul_one] at dir
    grind only
  have d' := Rat.mul_le_mul_of_nonneg_left dh
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤48) C0) C0)
  have dd := Rat.mul_le_mul_of_nonneg_left d' (Rat.mul_nonneg p p)
  have stop := Rat.mul_le_mul_of_nonneg_left stops pow0
  have e := Rat.mul_le_mul_of_nonneg_right fees (Rat.mul_nonneg p p)
  unfold activeFee driftBill singleLoss crossBudget
  change _ ≤ _
  simp only [Rat.one_mul,Rat.pow_succ] at dd stop e ⊢
  grind only

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
