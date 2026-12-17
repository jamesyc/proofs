module
public import BHPT.SolMarkedColumnRows

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.ProtectedBulkColumn
open Coins Nibble PinColor Binary
variable {v g c : Nat} (C : ProtectedBulkColumn v g c) (P : BulkPaint v g c)

theorem verified (d : Nat) (home : Fin g→Fin v→Prop) (names : P.bank.named home)
    (E : Name v g→List (Name v g)) (cover : ∀ {x y},hubIncidence home x y→y∈E x)
    (D : Nat) (degree : ∀ x,(E x).length≤D)
    (M : Nat) (v0 : 0<v) (M0 : 0<M) (cal : C.column.Calibrated M)
    (small : 2*bulkReadAmplifier C.column.arity c D P.rounds d*M≤sampleScale v) :
    VerifiedReadBudget (allNativePorts v g) (C.outer P) (sampleScale v) ∧
    (∀ k,VerifiedReadBudget (planAddresses (bulkPlanSize P k) P.rounds)
      (C.middle P d k) (sampleScale v)) ∧
    (∀ k ω,VerifiedReadBudget (colorTapeAddresses P.stock (allNativePorts v g))
      (C.late P d k ω) (sampleScale v)) := by
  let R := bulkReadAmplifier C.column.arity c D P.rounds d
  have r0 : 0<R := bulk_read_amplifier_pos ..
  have raw := C.column.verified P d home names E cover D degree M v0 M0 cal
    (Nat.le_trans (Nat.mul_le_mul_right M
      (show R≤2*R from Nat.le_mul_of_pos_left R (by decide))) small)
  refine ⟨?_,fun k=>C.middle_fit P d k _ (raw.2.1 k),fun k ω=>C.late_fit P d k ω _ (raw.2.2 k ω)⟩
  obtain ⟨_,_,oW,oT,_,_⟩ := bulk_read_amplifier_bounds C.column.arity c D P.rounds d
  let U := allNativePorts v g
  have nodup : U.Nodup := addresses_nodup _ _
  have aBound : C.column.arity≤R := Nat.le_trans
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))) oW
  have rW (x : NativePort v g) : addressWidth (C.column.early P) x≤(R:Rat)*C.column.cap := by
    have a := C.column.column_width (BulkWire.early P) (BulkWire.early_unit P)
      (hubIncidence home) E cover D degree 2 x (atomPair (literalPort x)) (by
        intro z h
        rw [BulkWire.early_support] at h
        exact pair_reverse (hub_incidence_symm home)
          (native_forecast_proxy P.bank home names _ _ h))
    exact Rat.le_trans a (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr oW) C.column.cap0)
  have rT : rangeTotal U (C.column.early P)≤(C.column.count:Rat)*((R:Rat)*C.column.cap) := by
    have a := C.column.column_total (BulkWire.early P) (BulkWire.early_unit P) U nodup _ (by
      intro z
      rw [BulkWire.early_support]
      have w := native_input_ports_count P.bank home names E cover D degree _ nodup z.atPort.1
      apply Nat.le_trans _ w
      apply List.Nodup.length_le_of_subset (nodup.filter _)
      intro x hx
      obtain ⟨m,u⟩ := List.mem_filter.mp hx
      simp only [decide_eq_true_eq] at u
      exact List.mem_filter.mpr ⟨m,decide_eq_true u⟩)
    exact Rat.le_trans a (Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr oT) C.column.cap0) Rat.natCast_nonneg)
  let B := (2:Rat)*(R:Rat)*C.column.cap
  have B0 : 0≤B := Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) C.column.cap0
  have w (x : NativePort v g) : addressWidth (C.outer P) x≤B := by
    have e := C.outer_width P x
    have b := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr aBound) C.column.cap0
    have a := rW x
    dsimp only [B]
    grind
  have h : rangeTotal U (C.outer P)≤(C.column.count:Rat)*B := by
    have e := C.outer_total P
    have b := Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (show 1≤R from r0)) C.column.cap0
    simp only [Rat.natCast_ofNat,Rat.one_mul] at b
    have z := Rat.mul_le_mul_of_nonneg_left b (Rat.natCast_nonneg (a:=C.column.count))
    change rangeTotal U (C.outer P) ≤ rangeTotal U (C.column.early P)+(C.column.count:Rat)*C.column.cap at e
    dsimp only [B]
    grind
  apply read_budget_of_envelope U _ _ B _ B0 w h
  apply sample_amplification_fits v (2*R*M) v0 (Nat.mul_pos (Nat.mul_pos (by decide) r0) M0) small
  · exact Rat.mul_nonneg Rat.natCast_nonneg B0
  · apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr v0)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))]
    have b := Rat.mul_le_mul_of_nonneg_left cal.2.1
      (Rat.mul_nonneg (by decide : (0:Rat)≤2) (Rat.natCast_nonneg (a:=R)))
    dsimp only [B]
    simp only [Rat.natCast_mul,Rat.natCast_ofNat]
    grind
  · have b := Rat.mul_le_mul_of_nonneg_left cal.2.2
      (Rat.mul_nonneg (by decide : (0:Rat)≤2) (Rat.natCast_nonneg (a:=R)))
    dsimp only [B]
    simp only [Rat.natCast_mul,Rat.natCast_ofNat]
    grind

end BHPT.AtomPrep.PinMerge.ProtectedBulkColumn
