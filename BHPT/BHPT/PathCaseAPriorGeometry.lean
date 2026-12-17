module
public import BHPT.PathCaseAOldGateFinite

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor Binary

variable {v g c : Nat} {H : List (HubPlacement v g)} {P : BulkPaint v g c}
    {A : BulkHubOffer P H} (M : BulkSelection A)

theorem path_prior_guard_subpower (C j D oldN sN : Nat) (C0 : 0<C)
    (rail : let z := C*(v.log2.log2+1)^j
      D+1≤2^z ∧ M.radius≤z ∧ M.Z.length*D≤2^z ∧ M.Z.length≤2^z ∧ oldN≤2^z ∧ sN≤2^z ∧
      (∀ y,(oldNeighbors M.old y).length≤2^z) ∧
      (∀ y,(PinColumnGuard.skeletonRows M.sk y).length≤2^z)) :
    (∀ y,D*(1+(oldNeighbors M.old y).length+(PinColumnGuard.skeletonRows M.sk y).length+
      (D+1)^M.radius+M.Z.length*D)≤2^((8*C^2)*(v.log2.log2+1)^(2*j))) ∧
    M.guardCap D oldN sN+oldN≤2^((8*C^2)*(v.log2.log2+1)^(2*j)) := by
  let z := C*(v.log2.log2+1)^j
  have z0 : 0<z := Nat.mul_pos C0 (Nat.pow_pos (by omega))
  obtain ⟨d,r,h,list,o,s,old,sk⟩ := rail
  have eq : 8*z^2=(8*C^2)*(v.log2.log2+1)^(2*j) := by
    unfold z
    rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm j 2,Nat.mul_assoc]
  rw [←eq]
  constructor
  · intro y
    exact Nat.le_trans (guard_column_exponent z D M.radius _ _ _ z0 d r (old y) (sk y) h)
      (Nat.pow_le_pow_right (by decide) (by omega))
  unfold BulkSelection.guardCap
  let m : Nat := 2^z
  have m2 : 2≤m := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 1≤z from z0)
  have m1 : 0<m := by omega
  have D' : D≤m := Nat.le_trans (Nat.le_succ _) d
  have round : (D+1)^M.radius≤m^z :=
    Nat.le_trans (Nat.pow_le_pow_left d _) (Nat.pow_le_pow_right m1 r)
  have h' : m≤m^z := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right m1 (show 1≤z from z0)
  have budget : sN+oldN+(D+1)^M.radius+M.Z.length+1+oldN≤6*m^z := by
    change sN≤m at s
    change oldN≤m at o
    change M.Z.length≤m at list
    omega
  have large : (6:Nat)≤m^3 := Nat.le_trans (by decide : (6:Nat)≤2^3) (Nat.pow_le_pow_left m2 _)
  have x := Nat.mul_le_mul_right (m^z) large
  have exp : z*(3+z)≤8*z^2 := by
    rw [Nat.pow_two,Nat.mul_add,Nat.mul_comm z 3]
    have t : z≤z*z := by simpa using Nat.mul_le_mul_right z z0
    omega
  exact Nat.le_trans (Nat.le_trans budget x) (by
    rw [←Nat.pow_add]
    change (2^z)^(3+z)≤_
    rw [←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) exp)

end BHPT.AtomPrep.PinMerge
