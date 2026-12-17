module
public import BHPT.AtomBackupSweep

@[expose] public section

namespace BHPT.AtomPrep

open Coins Nibble Binary
variable {v g j : Nat} {S : Fin j→AtomTemplate v g}

theorem standardBackupShelf (U : List (Fin j)) (M K : Nat) (M0 : 0<M)
    (rank : ∀ a,(S a).free≤K) (fixed : ∀ a∈U,(S a).fixed≤2)
    (total : U.length≤2*M*M)
    (guests : ∀ i,count U (fun a => decide ((S a).guest=i))≤M)
    (anchors : ∀ x,count U (fun a => decide (x∈backupFixed (S := S) a))≤M) :
    BackupShelf S U M K (2*K*M) (K*M) M where
  forestRank := rank
  onlyTwoAnchors := fixed
  hotCharge := by
    have p := Nat.mul_le_mul_right K total
    have e : 2*M*M*K=M*(2*K*M) := by
      simp only [Nat.mul_comm,Nat.mul_left_comm]
    rw [e] at p
    rw [Nat.mul_add,Nat.mul_one]
    omega
  guestCharge i := by simpa only [Nat.mul_comm K M] using Nat.mul_le_mul_right K (guests i)
  attachCharge := anchors

/-- The familiar square-root repair tolerance: normalized one-site
hazard is charged against M placements, and normalized two-site
hazard is charged against M squared. This is a relative budget,
not a numerical BHPT cutoff. -/
theorem standard_backup_pressure_bound (U : List (Fin j)) (K M : Nat) (p q : Rat) (p0 : 0≤p) (q0 : 0≤q)
    (total : U.length≤2*M*M)
    (one : (M:Rat)*p≤1/(100*((K:Rat)+1)))
    (two : (M:Rat)*(M:Rat)*q≤1/(100*((K:Rat)+1))) :
    ((2*K*M:Nat):Rat)*p+((K*M:Nat):Rat)*p+
      ((2*((K+1)*M+2*M):Nat):Rat)*p+((U.length*(K+1):Nat):Rat)*q≤2/25 := by
  have A := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_right (K+1) total)) q0
  let X := (M:Rat)*p
  let Y := (M:Rat)*(M:Rat)*q
  let k := (K:Rat)+1
  have k0 : 0<k := by dsimp [k]; have p : 0≤(K:Rat) := Rat.natCast_nonneg; grind
  have X0 : 0≤X := Rat.mul_nonneg Rat.natCast_nonneg p0
  have Y0 : 0≤Y := Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) q0
  have e : ((2*K*M:Nat):Rat)*p+((K*M:Nat):Rat)*p+
      ((2*((K+1)*M+2*M):Nat):Rat)*p+((2*M*M*(K+1):Nat):Rat)*q=
      (5*(K:Rat)+6)*X+2*k*Y := by
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
    dsimp only [X,Y,k]
    grind
  have z : (5*(K:Rat)+6)*X+2*k*Y≤6*k*X+2*k*Y := by
    have z : 5*(K:Rat)+6≤6*k := by dsimp [k]; have a : 0≤(K:Rat) := Rat.natCast_nonneg; grind
    exact rat_add_le (Rat.mul_le_mul_of_nonneg_right z X0) Rat.le_refl
  have n₁ : 0≤6*k := Rat.mul_nonneg (by decide) (Rat.le_of_lt k0)
  have n₂ : 0≤2*k := Rat.mul_nonneg (by decide) (Rat.le_of_lt k0)
  have r : 6*k*X+2*k*Y≤(8*k)*(100*k)⁻¹ := by
    have a := rat_add_le (Rat.mul_le_mul_of_nonneg_left one n₁) (Rat.mul_le_mul_of_nonneg_left two n₂)
    change 6*k*X+2*k*Y≤_ at a
    rw [Rat.div_def,Rat.one_mul] at a
    have b : 6*k*(100*k)⁻¹+2*k*(100*k)⁻¹=(8*k)*(100*k)⁻¹ := by grind
    exact b ▸ a

  have c : (8*k)*(100*k)⁻¹=2/25 := by
    have d : (0:Rat)<100*k := Rat.mul_pos (by decide) k0
    have e : (8:Rat)*k=(2/25:Rat)*(100*k) := by
      rw [←Rat.mul_assoc,show (2/25:Rat)*100=8 by decide +kernel]
    rw [e,Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt d),Rat.mul_one]
  grind

theorem standard_backup_pressure (U : List (Fin j)) (K M : Nat) (p q : Rat) (p0 : 0≤p) (q0 : 0≤q)
    (total : U.length≤2*M*M)
    (one : (M:Rat)*p≤1/(100*((K:Rat)+1)))
    (two : (M:Rat)*(M:Rat)*q≤1/(100*((K:Rat)+1))) :
    ((2*K*M:Nat):Rat)*p+((K*M:Nat):Rat)*p+
      ((2*((K+1)*M+2*M):Nat):Rat)*p+((U.length*(K+1):Nat):Rat)*q<1 := by
  have h := standard_backup_pressure_bound U K M p q p0 q0 total one two
  grind

end BHPT.AtomPrep
