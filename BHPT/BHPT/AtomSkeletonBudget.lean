module
public import BHPT.AtomSkeletonPartner

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble TerminalMoments

private theorem pow_two_mono {a b : Nat} (h : a≤b) : (2:Nat)^a≤2^b :=
  Nat.pow_le_pow_right (by decide) h

theorem skeleton_sparse_integer (z D F cap r X Z : Nat)
    (Db : D≤2^z) (Fb : F≤2^z) (cb : cap≤2^z) (rb : r≤z) (Xb : X≤2^z) (Zb : Z≤2^z) :
    (2*F+1)*(D+max F cap+1)^r+(D+max F cap+1)^7+X+Z≤2^((z+10)^2+2) := by
  let P : Nat := 2^z
  let w : Nat := (z+10)^2
  let d := D+max F cap+1
  have q₀ : 0<P := Nat.pow_pos (by decide)
  have ps : (2:Nat)^(z+2)=4*P := by rw [Nat.pow_add,Nat.mul_comm]
  have f : 2*F+1≤2^(z+2) := by
    rw [ps]
    change F≤P at Fb
    omega
  have M : max F cap≤P := Nat.max_le.mpr ⟨Fb,cb⟩
  have b : d≤2^(z+2) := by
    rw [ps]
    change D≤P at Db
    dsimp only [d]
    omega
  have p₁ := Nat.mul_le_mul f (Nat.pow_le_pow_left b r)
  rw [←Nat.pow_mul,←Nat.pow_add] at p₁
  have e₁ : z+2+(z+2)*r≤w := by
    rw [Nat.add_comm (z+2),←Nat.mul_succ,(show w=(z+10)*(z+10) from Nat.pow_two _)]
    exact Nat.mul_le_mul (by omega) (by omega)
  have a₁ := Nat.le_trans p₁ (pow_two_mono e₁)
  have p₂ := Nat.pow_le_pow_left b 7
  rw [←Nat.pow_mul] at p₂
  have e₂ : (z+2)*7≤w := by
    rw [show w=(z+10)*(z+10) from Nat.pow_two _]
    exact Nat.mul_le_mul (by omega) (by omega)
  have a₂ := Nat.le_trans p₂ (pow_two_mono e₂)
  have p₃ : z≤w := by
    rw [show w=(z+10)*(z+10) from Nat.pow_two _]
    have t := Nat.mul_le_mul (show z≤z+10 from by omega) (show 1≤z+10 from by omega)
    simpa only [Nat.mul_one] using t
  have a₃ := Nat.le_trans Xb (pow_two_mono p₃)
  have a₄ := Nat.le_trans Zb (pow_two_mono p₃)
  change (2*F+1)*d^r+d^7+X+Z≤2^(w+2)
  rw [Nat.pow_add,show 2^2=4 by decide,Nat.mul_comm (2^w) 4]
  omega

/-- Non-saturation geometric exclusions are negligible uniformly
for the actual fixed-plus-current incidence graph. The weight
loss on saturated hosts is kept as its own explicit reserve,
rather than incorrectly treating it as a sparse ball. -/
def skeletonMassCutoff (C j : Nat) (env : Rat) : Nat :=
  max 1 (max (commonAmplificationCutoff ((C+10)^2+2) (2*j)) (sampleScaleCutoff (natCeil (4*env))))

theorem skeleton_mass_room_from_cutoff (C j : Nat) (env : Rat) (E0 : 0≤env) :
    ∀ v≥skeletonMassCutoff C j env,∀ (D F cap r X Z S : Nat),
      (let z := C*(v.log2.log2+1)^j
       D≤2^z ∧ F≤2^z ∧ cap≤2^z ∧ r≤z ∧ X≤2^z ∧ Z≤2^z) →
      (S:Rat)*env≤(v:Rat)/4 →
      ((((2*F+1)*(D+max F cap+1)^r+(D+max F cap+1)^7+X+Z+S):Nat):Rat)*env≤(v:Rat)/2 := by
  let a := natCeil (4*env)
  have capA := (natCeil_between (4*env) (Rat.mul_nonneg (by decide) E0)).1
  let b := commonAmplificationCutoff ((C+10)^2+2) (2*j)
  let c := sampleScaleCutoff a
  intro v vv D F cap r X Z S lim sat
  change max 1 (max b c)≤v at vv
  have v0 : 0<v := Nat.lt_of_lt_of_le (by decide) (Nat.le_trans (Nat.le_max_left ..) vv)
  obtain ⟨Db,Fb,cb,rb,Xb,Zb⟩ := lim
  let u := v.log2.log2+1
  let z := C*u^j
  let G := (2*F+1)*(D+max F cap+1)^r+(D+max F cap+1)^7+X+Z
  have h := skeleton_sparse_integer z D F cap r X Z Db Fb cb rb Xb Zb
  have on : 1≤u^j := Nat.succ_le_of_lt (Nat.pow_pos (by omega))
  have a₁ : z+10≤(C+10)*u^j := by
    rw [Nat.add_mul]
    have q := Nat.mul_le_mul_left 10 on
    change 10*1≤10*u^j at q
    change C*u^j+10≤C*u^j+10*u^j
    omega
  have p := Nat.pow_le_pow_left a₁ 2
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm j 2] at p
  have on₂ : 1≤u^(2*j) := Nat.succ_le_of_lt (Nat.pow_pos (by omega))
  have e : (z+10)^2+2≤((C+10)^2+2)*u^(2*j) := by
    rw [Nat.add_mul]
    have q := Nat.mul_le_mul_left 2 on₂
    change 2*1≤2*u^(2*j) at q
    omega
  have bp := common_amplification_from_cutoff ((C+10)^2+2) (2*j) v (Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) vv)
  have gS : G≤sampleScale v := Nat.le_trans h (Nat.le_trans (pow_two_mono e) bp)
  let q := (sampleScale v:Rat)
  have am := sample_scale_from_cutoff a v (Nat.le_trans (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)) vv)
  have ec : 4*env≤q := Rat.le_trans capA (Rat.natCast_le_natCast.mpr am)
  have p₀ := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr gS) E0
  have p₁ := Rat.mul_le_mul_of_nonneg_right ec (show 0≤q from Rat.natCast_nonneg)
  have k := Nat.le_trans (Nat.pow_le_pow_right (sample_scale_pos v) (show 2≤4 by decide))
    (sample_scale_fourth v v0)
  have k' : q*q≤(v:Rat) := by
    simpa only [q,Rat.natCast_pow,Rat.pow_succ,Rat.pow_zero,Rat.one_mul] using Rat.natCast_le_natCast.mpr k
  have res : ((G:Nat):Rat)*env≤(v:Rat)/4 := by
    have t : 4*((G:Rat)*env)≤(v:Rat) := by grind
    have le := Rat.mul_le_mul_of_nonneg_right t
      (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<4)))
    have c := Rat.mul_inv_cancel (4:Rat) (by decide)
    simp only [Rat.div_def]
    grind
  change (↑(G+S):Rat)*env≤(v:Rat)/2
  rw [Rat.natCast_add,Rat.add_mul]
  have c := rat_add_le res sat
  have e' : (4:Rat)⁻¹+(4:Rat)⁻¹=(2:Rat)⁻¹ := by decide +kernel
  simp only [Rat.div_def,←Rat.mul_add,e'] at c ⊢
  exact c

theorem eventual_skeleton_mass_room (C j : Nat) (env : Rat) (E0 : 0≤env) :
    ∃ v₀ : Nat,∀ v≥v₀,∀ (D F cap r X Z S : Nat),
      (let z := C*(v.log2.log2+1)^j
       D≤2^z ∧ F≤2^z ∧ cap≤2^z ∧ r≤z ∧ X≤2^z ∧ Z≤2^z) →
      (S:Rat)*env≤(v:Rat)/4 →
      ((((2*F+1)*(D+max F cap+1)^r+(D+max F cap+1)^7+X+Z+S):Nat):Rat)*env≤(v:Rat)/2 :=
  ⟨skeletonMassCutoff C j env,skeleton_mass_room_from_cutoff C j env E0⟩

end BHPT.AtomPrep.PinMerge
