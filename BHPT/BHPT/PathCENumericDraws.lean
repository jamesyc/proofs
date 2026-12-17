module
public import BHPT.PathDOrderUnit

@[expose] public section

/-! A fixed rational precision at each of the otherwise unrelated
C permutation and E word draws. The C margin is measured in labels,
the E repair in total original requests. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine PinMerge TerminalMoments

def cPairPrice (K C : Nat) (γ : Rat) := ((2*(C+1)*(K+3):Nat):Rat)/γ

def cPairCoeff (K C : Nat) (γ : Rat) :=
  let A := cPairPrice K C γ
  natCeil (max 1 (max (2*A) (4*A*A)))

def cPairCutoff (K C p : Nat) (γ : Rat) :=
  2^(powDominanceCutoff (cPairCoeff K C γ) (2*(p+1)))

theorem c_pair_draw_finite {N K C p Q : Nat} {γ : Rat} (γ0 : 0<γ)
    (big : cPairCutoff K C p γ≤N) (cap : Q≤C*(N.log2+1)^p) :
    let z := γ*(N:Rat)
    let z0 : 0<z := Rat.mul_pos γ0 (Rat.natCast_pos.mpr
      (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) big))
    let D := (dyadicScale N K z z0).scale*((2*max 1 Q:Nat):Rat)
    D≤1/2 ∧ 2*D*D*(N:Rat)≤1/2 := by
  intro z z0 D
  have N0 : 0<N := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) big
  have Np := Rat.natCast_pos.mpr N0
  let h := ((N.log2+1:Nat):Rat)
  let A := cPairPrice K C γ
  have A0 : 0≤A := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr γ0))
  have h1 : 1≤h := by
    change ((1:Nat):Rat)≤((N.log2+1:Nat):Rat)
    exact Rat.natCast_le_natCast.mpr (by omega)
  have hp : 0≤h := by grind only
  have u (p : Nat) : 1≤h^p := by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [Rat.pow_succ]
      have e := Rat.mul_le_mul_of_nonneg_right ih hp
      rw [Rat.one_mul] at e
      exact Rat.le_trans h1 e
  have ready := (Nat.le_log2 (Nat.ne_of_gt N0)).mpr big
  have growth := two_pow_dominates_from_cutoff (cPairCoeff K C γ) (2*(p+1)) N.log2 ready
  have price := Rat.natCast_le_natCast.mpr (Nat.le_trans growth (Nat.log2_self_le (Nat.ne_of_gt N0)))
  simp only [Rat.natCast_mul,Rat.natCast_pow] at price
  change (cPairCoeff K C γ:Rat)*h^(2*(p+1))≤(N:Rat) at price
  have ml : 2*A≤(cPairCoeff K C γ:Rat) := by
    have b : 0≤max (1:Rat) (max (2*A) (4*A*A)) := by
      rw [Rat.max_def]; split <;> grind only
    have e := (natCeil_between _ b).1
    have t : 2*A≤max (1:Rat) (max (2*A) (4*A*A)) := by
      rw [Rat.max_def,Rat.max_def]
      split <;> split <;> grind only
    exact Rat.le_trans t e
  have mq : 4*A*A≤(cPairCoeff K C γ:Rat) := by
    have b : 0≤max (1:Rat) (max (2*A) (4*A*A)) := by
      rw [Rat.max_def]; split <;> grind only
    have e := (natCeil_between _ b).1
    have t : 4*A*A≤max (1:Rat) (max (2*A) (4*A*A)) := by
      rw [Rat.max_def,Rat.max_def]
      split <;> split <;> grind only
    exact Rat.le_trans t e
  let W := A*h^(p+1)
  have W0 : 0≤W := Rat.mul_nonneg A0 (Rat.pow_nonneg hp)
  have L : 2*W≤(N:Rat) := by
    have k : h^(p+1)≤h^(2*(p+1)) := by
      rw [show 2*(p+1)=p+1+(p+1) by omega,CPanel.product h (p+1) (p+1)]
      have r := Rat.mul_le_mul_of_nonneg_left (u (p+1)) (Rat.pow_nonneg hp (n:=p+1))
      simpa only [Rat.mul_one] using r
    have h := Rat.mul_le_mul_of_nonneg_right ml (Rat.pow_nonneg hp (n:=p+1))
    have c0 := Rat.le_trans (Rat.mul_nonneg (by decide) A0) ml
    have g := Rat.mul_le_mul_of_nonneg_left k c0
    unfold W
    grind only
  have V : 4*W*W≤(N:Rat) := by
    have r := Rat.mul_le_mul_of_nonneg_right mq (Rat.pow_nonneg hp (n:=2*(p+1)))
    rw [show 2*(p+1)=p+1+(p+1) by omega,CPanel.product h (p+1) (p+1)] at r price
    unfold W
    grind only
  have d0 : 0≤D := Rat.mul_nonneg (dyadicScale N K z z0).scale0 Rat.natCast_nonneg
  have wD : D*(N:Rat)≤W := by
    have Qr : max 1 Q≤(C+1)*(N.log2+1)^p := by
      have h : 1≤(N.log2+1)^p := Nat.pow_pos (by omega)
      have e : C*(N.log2+1)^p≤(C+1)*(N.log2+1)^p := Nat.mul_le_mul_right _ (by omega)
      have f : (N.log2+1)^p≤(C+1)*(N.log2+1)^p := by rw [Nat.add_mul,Nat.one_mul]; omega
      omega
    have T := Rat.natCast_le_natCast.mpr Qr
    simp only [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_add,Rat.natCast_ofNat] at T
    have id : h=(N.log2:Rat)+1 := by unfold h; rw [Rat.natCast_add,Rat.natCast_ofNat]
    rw [←id] at T
    have γi := Rat.le_of_lt (Rat.inv_pos.mpr γ0)
    have pos := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2)
      (Rat.add_nonneg (Rat.natCast_nonneg (a:=K)) (by decide : (0:Rat)≤3))) (Rat.mul_nonneg hp γi)
    have v := Rat.mul_le_mul_of_nonneg_left T pos
    change ((dyadicOrder N K:Rat)/z)*((2*max 1 Q:Nat):Rat)*(N:Rat)≤W
    rw [Rat.natCast_mul,Rat.natCast_ofNat]
    unfold W A cPairPrice dyadicOrder z
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat,Rat.div_def,Rat.inv_mul_rev,Rat.pow_succ]
    have c := Rat.inv_mul_cancel (N:Rat) (Rat.ne_of_gt Np)
    rw [←id]
    grind only
  constructor
  · apply Rat.le_of_mul_le_mul_right _ Np
    grind only
  · have x0 := Rat.mul_nonneg d0 (Rat.le_of_lt Np)
    have q := Rat.mul_le_mul_of_nonneg_right wD x0
    have r := Rat.mul_le_mul_of_nonneg_left wD W0
    apply Rat.le_of_mul_le_mul_right _ Np
    grind only

def eRepairQuota (t : Nat) (ε : Rat) := natCeil (ε*(t:Rat)+1)

theorem e_repair_quota {t : Nat} {ε : Rat} (t40 : 40≤t) (ε0 : 0≤ε) (ε1 : ε≤1/40) :
    ε*(t:Rat)+1≤(eRepairQuota t ε:Rat) ∧ (eRepairQuota t ε:Rat)+ε*(t:Rat)<(t:Rat)/10 := by
  have eT := Rat.mul_nonneg ε0 (Rat.natCast_nonneg (a:=t))
  obtain ⟨lo,hi⟩ := natCeil_between (ε*(t:Rat)+1) (Rat.add_nonneg eT (by decide))
  have p : (40:Rat)≤(t:Rat) := Rat.natCast_le_natCast.mpr t40
  have q := Rat.mul_le_mul_of_nonneg_right ε1 (Rat.natCast_nonneg (a:=t))
  exact ⟨lo,by unfold eRepairQuota; grind only⟩

theorem e_pressure_menu_count {v j q n t : Nat}
    (v16 : 16≤v) (j0 : j≤v) (q0 : q≤v) (s : n≤v*v) (l : t≤v*v) :
    3*(7*t+3*(j*q)+11*n)+10≤v^4 := by
  have jq := Nat.mul_le_mul j0 q0
  have h := Nat.mul_le_mul_left (v*v) (show 256≤v^2 from Nat.pow_le_pow_left v16 2)
  have a : 1≤v*v := Nat.mul_pos (by omega) (by omega)
  rw [show 4=2+2 by decide,Nat.pow_add,Nat.pow_two v] at *
  omega

end BHPT.PathCase.StageG
