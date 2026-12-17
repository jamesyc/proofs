module
public import BHPT.PhysicalSample
public import BHPT.TerminalNativeHubBands

@[expose] public section

/-! Incoming retention has an exponent count times the actual dyadic
loss, not an exponent in the degree ceiling. Price their product in
the same log-log envelope as the guarded rows. -/
namespace BHPT.AtomPrep.Decomp.Stage
open PinMerge Coins Nibble PinSample TerminalMoments

structure IncomingPrices (v H j D exp : Nat) (M ζ u : Rat) : Prop where
  guard : bulkGuardCutoff (5*(6*H)^2) (2*j) M ζ≤v
  retention : ((retentionScale (2*(D+1)) u * dyadicOrder v exp:Nat):Rat)≤u*(v:Rat)/2
  integral : u⁻¹≤(v:Rat)

theorem incoming_prices_of_old {v H j D exp : Nat} {M ζ u : Rat} (u0 : 0<u)
    (old : incomingProofCutoff (6*H) j D exp M ζ u≤v) :
    IncomingPrices v H j D exp M ζ u := by
  obtain ⟨guard,tail,int⟩ := incoming_proof_cutoff_spec (6*H) j D exp v M ζ u old
  exact ⟨guard,pin_retention_large _ _ _ u u0 tail,int⟩

def retentionPrice (exp : Nat) (u : Rat) := (8*u⁻¹+2)*((exp+3:Nat):Rat)

def measuredIncomingCutoff (H j exp : Nat) (M ζ u : Rat) :=
  max (bulkGuardCutoff (5*(6*H)^2) (2*j) M ζ)
    (max (bulkGuardCutoff (2*H) j (retentionPrice exp u) u) (natCeil u⁻¹))

private theorem priced_retention (D v exp : Nat) {u : Rat} (u0 : 0<u) :
    ((retentionScale (2*(D+1)) u*dyadicOrder v exp:Nat):Rat)≤
    (((D+1)*(v.log2+1):Nat):Rat)*retentionPrice exp u := by
  have c := Rat.le_of_lt (Rat.inv_pos.mpr u0)
  have q := (natCeil_between _ (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤4)
    (Rat.natCast_nonneg (a:=2*(D+1)))) c)).2
  have w : (retentionScale (2*(D+1)) u:Rat)≤((D+1:Nat):Rat)*(8*u⁻¹+2) := by
    have d : 1≤((D+1:Nat):Rat) := Rat.natCast_le_natCast.mpr (show (1:Nat)≤D+1 by omega)
    unfold retentionScale
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at q d ⊢
    grind only
  have p := Rat.mul_le_mul_of_nonneg_right w (Rat.natCast_nonneg (a:=dyadicOrder v exp))
  simp only [retentionPrice,Rat.natCast_mul,dyadicOrder] at p ⊢
  exact Rat.le_trans p (by grind only)

private theorem actual_log_factor (v : Nat) :
    v.log2+1≤2^(v.log2.log2+1) := by
  by_cases h : v.log2=0
  · rw [h]; decide
  exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)

theorem measured_incoming {v H j D exp : Nat} {M ζ u : Rat} (u0 : 0<u)
    (poly : D+1≤2^(H*(v.log2.log2+1)^j))
    (order : v.log2.log2+1≤H*(v.log2.log2+1)^j)
    (big : measuredIncomingCutoff H j exp M ζ u≤v) :
    IncomingPrices v H j D exp M ζ u := by
  unfold measuredIncomingCutoff at big
  have more := Nat.le_trans (Nat.le_max_right ..) big
  have a := Nat.le_trans (Nat.le_max_left ..) more
  have c := Rat.le_of_lt (Rat.inv_pos.mpr u0)
  have t := Rat.le_trans (natCeil_between _ c).1
    (Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.le_max_right ..) more))
  have m0 : 0≤retentionPrice exp u := Rat.mul_nonneg
    (Rat.add_nonneg (Rat.mul_nonneg (by decide) c) (by decide)) Rat.natCast_nonneg
  have p := Nat.mul_le_mul poly (Nat.le_trans (actual_log_factor v)
    (Nat.pow_le_pow_right (show 0<2 by decide) order))
  rw [←Nat.pow_add,←Nat.two_mul,←Nat.mul_assoc] at p
  have z := bulk_guard_from_cutoff (2*H) j (retentionPrice exp u) u m0 u0 v a _ p
  have y := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a:=(D+1)*(v.log2+1))) m0)
    (Rat.le_of_lt u0)
  refine ⟨Nat.le_trans (Nat.le_max_left ..) big,Rat.le_trans (priced_retention D v exp u0) ?_,t⟩
  have n := Rat.mul_nonneg (Rat.le_of_lt u0) (Rat.natCast_nonneg (a:=v))
  simp only [Rat.div_def] at z ⊢
  grind only

end BHPT.AtomPrep.Decomp.Stage
