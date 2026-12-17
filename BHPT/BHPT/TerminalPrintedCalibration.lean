module
public import BHPT.TerminalPrintedRead
public import BHPT.AtomBulkFinishColumnRoster
public import BHPT.BinaryExplicitParameters

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open TerminalMoments

/-- Enrolling the incoming and printed rows consumes only one polynomial
degree of headroom, independent of the arity or the number of hubs.
The same dyadic sampler can use exponent `8*(k+1)`. -/
theorem terminal_enrolled_count (v k J H Y : Nat) (v16 : 16 ≤ v) (k1 : 1 ≤ k)
    (count : J+H+Y ≤ v^k) : J+H+Y+2*v ≤ v^(k+1) := by
  have h : v ≤ v^k := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0 < v by omega) k1
  have triple : J+H+Y+2*v ≤ 3*v^k := by omega
  rw [Nat.pow_succ,Nat.mul_comm (v^k) v]
  exact Nat.le_trans triple (Nat.mul_le_mul_right _ (by omega))

theorem terminal_enrolled_count_dyadic (v k J H Y : Nat) (v16 : 16 ≤ v) (k1 : 1 ≤ k)
    (count : J+H+Y ≤ v^k) : J+H+Y+2*v ≤ sampleScale v^(8*(k+1)) :=
  sample_scale_test_count v _ (k+1) v16 (terminal_enrolled_count v k J H Y v16 k1 count)

/-- The terminal printed-degree loss is paid on the paper's
`ε*v` scale, including the dropped diagonal. The constant depends
only on the global stock floor, never the atom size. -/
theorem printed_fee_from_stock {v g : Nat} {B : NativeBank v g} {A : SColorScale}
    (T : SColorTargets B A) (v0 : 0 < v) (θ δ ζ e : Rat) (θ0 : 0 < θ) (stock : θ ≤ A.stock)
    (zsmall : ζ ≤ A.ζ) (δsmall : δ ≤ ζ/8) (esmall : e ≤ ζ/8)
    (large : natCeil (2/A.ε) ≤ v) :
    TerminalDegreeProbe.fee A v δ e ≤ (1+2/θ)*A.ε*(v:Rat) := by
  let y : Fin v := ⟨0,v0⟩
  have δA : A.δ ≤ 1 := Rat.le_trans (T.remainderRoom y y).1 (T.remainderRoom y y).2
  have εA : A.ε*A.δ ≤ A.ε := by
    simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left δA (Rat.le_of_lt A.ε0)
  have zA := A.physicalRoom
  have sAp := A.σ0
  have zε : ζ ≤ A.ε := by grind
  have se : 3*δ+e ≤ A.ε/2 := by
    simp only [Rat.div_def] at δsmall esmall ⊢
    have one : (8:Rat)⁻¹ = (2:Rat)⁻¹ / 4 := by decide +kernel
    simp only [Rat.div_def] at one
    grind
  have sp : 0 < A.stock := SColorTargets.stock_pos
  have si := Rat.inv_pos.mpr sp
  have ti := Rat.inv_pos.mpr θ0
  have iq := Rat.mul_le_mul_of_nonneg_right stock (Rat.le_of_lt (Rat.mul_pos si ti))
  have is := Rat.mul_inv_cancel _ (Rat.ne_of_gt sp)
  have it := Rat.mul_inv_cancel _ (Rat.ne_of_gt θ0)
  have i_le : A.stock⁻¹ ≤ θ⁻¹ := by grind
  have iw := Rat.mul_le_mul_of_nonneg_left i_le
    (Rat.mul_nonneg (by decide : (0:Rat) ≤ 2) (Rat.le_of_lt A.ε0))
  have invε := Rat.inv_pos.mpr A.ε0
  have size := nat_ceiling_cutoff (2/A.ε) (Rat.mul_nonneg (by decide) (Rat.le_of_lt invε)) v large
  have twice := Rat.mul_le_mul_of_nonneg_right size (Rat.le_of_lt A.ε0)
  have round : 1 ≤ (A.ε/2)*(v:Rat) := by
    have ee := Rat.div_mul_cancel (a := 2) (Rat.ne_of_gt A.ε0)
    rw [ee] at twice
    simp only [Rat.div_def]
    grind
  unfold TerminalDegreeProbe.fee
  have summed : 3*δ+e+2*A.ε*A.stock⁻¹ ≤ A.ε/2+2*A.ε*θ⁻¹ := by grind
  have upd := Rat.mul_le_mul_of_nonneg_right summed
    (Rat.natCast_nonneg (a := v))
  simp only [Rat.div_def] at upd round ⊢
  grind

end BHPT.AtomPrep.PinMerge
