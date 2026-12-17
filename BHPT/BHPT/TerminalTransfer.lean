module
public import BHPT.BinaryNativeFinish

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat}

/-- Raw deterministic density arrays at the last S interface. A
terminal request is indexed by its unique (actual host,guest) pair.
This is just a reindexing of the terminal-leaf indices in Atoms §8. -/
structure TerminalDensities (v g : Nat) where
  far : Directed v→Bool
  joint : Request v g→Directed v→Rat
  parent : Request v g→Fin v→Rat
  physical : Directed v→Rat
  mask : Fin g→Fin v→Rat

def terminalNative (Q : List (Request v g)) (allow : Fin g×Fin v→Bool) (J : TerminalDensities v g)
    (t : EdgeTag v) (i : Fin g) : Rat :=
  if eligible Q allow t i then
    if J.far t.arc then
      J.joint (t.arc.1,i) t.arc/
        ((v:Rat)*J.parent (t.arc.1,i) t.arc.1*J.physical t.arc*J.mask i t.arc.2)
    else 1/(2*((guestsAt Q allow t).length:Rat))
  else 0

theorem terminal_native_zero (Q : List (Request v g)) (allow : Fin g×Fin v→Bool)
    (J : TerminalDensities v g) (t : EdgeTag v) (i : Fin g) (h : eligible Q allow t i=false) :
    terminalNative Q allow J t i=0 := by
  unfold terminalNative
  rw [h]
  rfl

theorem close_direction_exact (Q : List (Request v g)) (allow : Fin g×Fin v→Bool)
    (J : TerminalDensities v g) (t : EdgeTag v) (close : J.far t.arc=false)
    (positive : 0<(guestsAt Q allow t).length) :
    directionMass (terminalNative Q allow J) t=1/2 := by
  let C := (guestsAt Q allow t).length
  let M : Rat := 1/(2*(C:Rat))
  unfold directionMass terminalNative
  simp only [close,Bool.false_eq_true,ite_false]
  rw [←sum_filter_as_ite,rat_sum_const]
  have p := Rat.natCast_pos.mpr positive
  have e := Rat.inv_mul_cancel (C:Rat) (Rat.ne_of_gt p)
  change ((C:Rat)*M)=(1:Rat)/2
  dsimp [M]
  simp only [Rat.div_def,Rat.inv_mul_rev,Rat.one_mul]
  grind

theorem close_pair_exact (Q : List (Request v g)) (allow : Fin g×Fin v→Bool)
    (J : TerminalDensities v g) (e : Edge v)
    (symmetric : ∀ t,J.far t=J.far t.swap) (local' : J.far (EdgeTag.arc (v := v) (e,true))=false)
    (p : ∀ b,0<(guestsAt Q allow (e,b)).length) :
    undirectedMass (terminalNative Q allow J) e=1 := by
  have close' : J.far (EdgeTag.arc (v := v) (e,false))=false := by
    rw [show EdgeTag.arc (v := v) (e,false)=(EdgeTag.arc (v := v) (e,true)).swap from rfl,←symmetric]
    exact local'
  rw [undirectedMass,close_direction_exact Q allow J (e,true) local' (p true),
    close_direction_exact Q allow J (e,false) close' (p false)]
  grind

/-- Uniform upper and lower bounds on every legal assignment, with the
same explicit margin on close and far pairs. The constant belongs to
the already-fixed ideal density law, not to the bulk precision. -/
theorem terminal_native_range (Q : List (Request v g)) (allow : Fin g×Fin v→Bool)
    (J : TerminalDensities v g) (m : Rat) (m0 : 0<m) (m1 : m≤1) (gsize : g≤2*v)
    (t : EdgeTag v) (i : Fin g) (legal : eligible Q allow t i=true)
    (available : m*(v:Rat)≤((guestsAt Q allow t).length:Rat))
    (joint : m≤J.joint (t.arc.1,i) t.arc ∧ J.joint (t.arc.1,i) t.arc≤m⁻¹)
    (par : m≤J.parent (t.arc.1,i) t.arc.1 ∧ J.parent (t.arc.1,i) t.arc.1≤m⁻¹)
    (physical : m≤J.physical t.arc ∧ J.physical t.arc≤m⁻¹)
    (mask : m≤J.mask i t.arc.2 ∧ J.mask i t.arc.2≤m⁻¹) :
    (m^4/4)/(v:Rat)≤terminalNative Q allow J t i ∧
      terminalNative Q allow J t i≤1/((m^4/4)*(v:Rat)) := by
  let c := m^4/4
  have m0' := Rat.le_of_lt m0
  have mr : 0<m⁻¹ := Rat.inv_pos.mpr m0
  have p : 0<(v:Rat) := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt t.arc.1.isLt)
  have hp := Rat.le_of_lt p
  have m4 : 0<m^4 := Rat.pow_pos m0
  have c0 : 0<c := Rat.mul_pos m4 (Rat.inv_pos.mpr (by decide))
  have m2 := rat_mul_le_pair m1 m1 m0' (by decide : (0:Rat)≤1)
  have m3 := rat_mul_le_pair m2 m1 m0' (by grind : (0:Rat)≤1*1)
  have m4' := rat_mul_le_pair m3 m1 m0' (by grind : (0:Rat)≤1*1*1)
  have m4hi : m^4≤m := by
    have t := Rat.mul_le_mul_of_nonneg_right m3 m0'
    simp only [Rat.one_mul] at t
    simpa only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] using t
  let C := ((guestsAt Q allow t).length:Rat)
  have a0 : m*(v:Rat)≤C := available
  have cc : C≤2*(v:Rat) := by
    have e := Nat.le_trans (List.length_filter_le (eligible Q allow t) (List.finRange g))
      (by simpa only [List.length_finRange] using gsize)
    exact Rat.le_trans (Rat.natCast_le_natCast.mpr e) (by simp only [Rat.natCast_mul,Rat.natCast_ofNat,Rat.le_refl])
  have cC : 0<C := by have h := Rat.mul_pos m0 p; grind
  unfold terminalNative
  rw [ite_eq_left legal]
  cases h : J.far t.arc
  · rw [ite_eq_right (by decide : ¬false=true)]
    have d0 : 0<2*C := Rat.mul_pos (by decide) cC
    have hi : 2*C≤4*(v:Rat) := by grind
    have lo : c*(v:Rat)≤2*C := by
      have le := Rat.mul_le_mul_of_nonneg_right m4hi hp
      change _≤_
      dsimp [c]
      grind
    have y : 1/(4*(v:Rat))≤1/(2*C) :=
      div_le_of_denominator (by decide) d0 hi
    have y' : c/(v:Rat)≤1/(4*(v:Rat)) := by
      have uv := Rat.le_of_lt (Rat.inv_pos.mpr p)
      have mv : m^4≤1 := Rat.le_trans m4hi m1
      have h := Rat.mul_le_mul_of_nonneg_right mv
        (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<4))) uv)
      dsimp [c]
      simp only [Rat.div_def,Rat.inv_mul_rev,Rat.one_mul]
      grind
    exact ⟨Rat.le_trans y' y,div_le_of_denominator (by decide) (Rat.mul_pos c0 p) lo⟩
  · rw [ite_eq_left rfl]
    let J₀ := J.joint (t.arc.1,i) t.arc
    let G₀ := J.parent (t.arc.1,i) t.arc.1
    let L₀ := J.physical t.arc
    let M₀ := J.mask i t.arc.2
    let D := (v:Rat)*G₀*L₀*M₀
    have g0 : 0<G₀ := by dsimp [G₀]; grind
    have l0 : 0<L₀ := by dsimp [L₀]; grind
    have k0 : 0<M₀ := by dsimp [M₀]; grind
    have j0 : 0≤J₀ := Rat.le_trans m0' joint.1
    have den : 0<D := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos p g0) l0) k0
    have Dhi := rat_mul_le_pair (rat_mul_le_pair (Rat.mul_le_mul_of_nonneg_left par.2 hp)
      physical.2 (Rat.le_of_lt l0) (Rat.mul_nonneg hp (Rat.le_of_lt mr)))
      mask.2 (Rat.le_of_lt k0) (Rat.mul_nonneg (Rat.mul_nonneg hp (Rat.le_of_lt mr)) (Rat.le_of_lt mr))
    have Dlo := rat_mul_le_pair (rat_mul_le_pair (Rat.mul_le_mul_of_nonneg_left par.1 hp)
      physical.1 m0' (Rat.mul_nonneg hp (Rat.le_of_lt g0)))
      mask.1 m0' (Rat.mul_nonneg (Rat.mul_nonneg hp (Rat.le_of_lt g0)) (Rat.le_of_lt l0))
    have bottom : m^4/(v:Rat)≤J₀/D := by
      apply Rat.le_of_mul_le_mul_right _ den
      rw [Rat.div_mul_cancel (Rat.ne_of_gt den)]
      have b : m^4/(v:Rat)*D≤m^4/(v:Rat)*((v:Rat)*m⁻¹*m⁻¹*m⁻¹) :=
        Rat.mul_le_mul_of_nonneg_left Dhi
          (Rat.mul_nonneg (Rat.le_of_lt m4) (Rat.le_of_lt (Rat.inv_pos.mpr p)))
      have im := Rat.mul_inv_cancel m (Rat.ne_of_gt m0)
      have iv := Rat.inv_mul_cancel (v:Rat) (Rat.ne_of_gt p)
      have E : m^4/(v:Rat)*((v:Rat)*m⁻¹*m⁻¹*m⁻¹)=m := by
        simp only [Rat.div_def,Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
        grind
      rw [E] at b
      exact Rat.le_trans b joint.1
    have top : J₀/D≤1/(m^4*(v:Rat)) := by
      apply Rat.le_of_mul_le_mul_right _ den
      rw [Rat.div_mul_cancel (Rat.ne_of_gt den)]
      have b : (1/(m^4*(v:Rat)))*((v:Rat)*m*m*m)≤(1/(m^4*(v:Rat)))*D :=
        Rat.mul_le_mul_of_nonneg_left Dlo
          (Rat.mul_nonneg (by decide : (0:Rat)≤1) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos m4 p))))
      have im := Rat.mul_inv_cancel m (Rat.ne_of_gt m0)
      have iv := Rat.inv_mul_cancel (v:Rat) (Rat.ne_of_gt p)
      have E : (1/(m^4*(v:Rat)))*((v:Rat)*m*m*m)=m⁻¹ := by
        simp only [Rat.div_def,Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.inv_mul_rev]
        grind
      rw [E] at b
      exact Rat.le_trans joint.2 b
    have c_le : c≤m^4 := by
      have e := Rat.div_mul_cancel (a := m^4) (by decide : (4:Rat)≠0)
      change c*4=m^4 at e
      grind
    exact ⟨Rat.le_trans (Rat.mul_le_mul_of_nonneg_right c_le (Rat.le_of_lt (Rat.inv_pos.mpr p))) bottom,
      Rat.le_trans top (div_le_of_denominator (by decide) (Rat.mul_pos c0 p)
        (Rat.mul_le_mul_of_nonneg_right c_le hp))⟩

end BHPT.TerminalMoments
