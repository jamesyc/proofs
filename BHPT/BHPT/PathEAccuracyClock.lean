module
public import BHPT.PathCActualPrices

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
variable {c d k b n m t : Nat} (U : Orders c d k)

def finishInv := 100*(U.z+3*precisionE U.K+1)
def finishTick : Rat := (U.finishInv:Rat)⁻¹

theorem finishTick_positive : 0<U.finishTick := Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by unfold finishInv; omega))

theorem e_accuracy_by_clock (large : U.threshold≤b)
    (s : EScale b (U.middle b) (U.pending b) n m t) {u : Rat}
    (pad : 8*(U.finishInv)≤hostOrder b)
    (u0 : 0≤u) (uCap : u≤U.finishTick*(hostOrder b:Rat))
    (η : s.η≤U.finishTick) (z : s.z≤U.finishTick*(hostOrder b:Rat))
    (ε : s.ε≤U.finishTick*((b:Rat)*(hostOrder b:Rat)))
    (jerr : s.jerr≤U.finishTick*(hostOrder b:Rat)) (Δ : s.Δ≤U.finishTick) :
    s.Accuracy (U.errors b) u (tolerance b U.K) := by
  let N := (hostOrder b:Rat)
  let θ := U.finishTick
  let B := (b:Rat)
  let P := (precisionE U.K:Rat)
  let Q := (U.z:Rat)
  let R := (U.finishInv:Rat)
  have b0 := (U.armNominal large).b0
  have N0 := Rat.natCast_nonneg (a:=hostOrder b)
  have θ0 := Rat.le_of_lt U.finishTick_positive
  have B0 := Rat.le_of_lt b0
  have P0 : 0<P := Rat.natCast_pos.mpr (precision_pos _)
  have Q0 : 0<Q := Rat.natCast_pos.mpr (by
    have p := (U.margins large).large
    have q : U.errors b=hostOrder b/U.z := rfl
    by_cases hz : U.z=0
    · rw [q,hz, Nat.div_zero] at p; omega
    · omega)
  have inv : θ*R=1 := Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (by unfold finishInv; omega)))
  have rθ : (8:Rat)≤θ*N := by
    have h : 8*R≤N := by simpa only [N,R,Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr pad
    have h' := Rat.mul_le_mul_of_nonneg_left h θ0
    have E : θ*(8*R)=8 := by rw [show θ*(8*R)=8*(θ*R) by grind only,inv,Rat.mul_one]
    rwa [E] at h'
  have Rp : R=100*(Q+3*P+1) := by
    unfold R finishInv Q P
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
  have PN : 60*P≤R := by grind only
  have QN : 16*Q≤R := by grind only
  have w : (hostOrder b:Rat)≤3*B := by
    have k : hostOrder b≤3*b := by
      have b' : 0<b := (U.armNominal large).bn
      unfold hostOrder
      omega
    simpa only [B,Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr k
  have calcP : 20*θ*N≤tolerance b U.K := by
    apply Rat.le_of_mul_le_mul_right _ P0
    rw [show tolerance b U.K*P=B from ratio_value (precision_pos _)]
    have h := Rat.mul_le_mul_of_nonneg_left w (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤20) θ0)
      (Rat.le_of_lt P0))
    have h' := Rat.mul_le_mul_of_nonneg_left PN θ0
    rw [inv] at h'
    have d := Rat.mul_le_mul_of_nonneg_right h' B0
    rw [Rat.one_mul] at d
    change 20*θ*N*P≤B
    calc
      _ = (20*θ*P)*N := by grind only
      _ ≤ (20*θ*P)*(3*B) := h
      _ = (θ*(60*P))*B := by grind only
      _ ≤ _ := d
  have M8 : 16*θ*N≤(4*(U.errors b):Nat) := by
    have pl := Nat.le_trans (show U.z≤U.finishInv from by unfold finishInv; omega)
      (Nat.le_trans (show U.finishInv≤8*U.finishInv from by omega) pad)
    have w' := Nat.mod_add_div (hostOrder b) U.z
    have r := Nat.mod_lt (hostOrder b) (Rat.natCast_pos.mp Q0)
    have j : 1≤hostOrder b/U.z := (Nat.le_div_iff_mul_le (Rat.natCast_pos.mp Q0)).mpr (by omega)
    have v := Nat.mul_le_mul_left U.z j
    rw [Nat.mul_one] at v
    have invD : hostOrder b≤2*U.z*U.errors b := by
      rw [show 2*U.z*U.errors b=2*(U.z*U.errors b) by ac_rfl]
      unfold errors
      omega
    have t : N≤2*Q*(U.errors b:Rat) := by simpa only [N,Q,Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr invD
    have h := Rat.mul_le_mul_of_nonneg_left QN θ0
    rw [inv] at h
    have p := Rat.mul_le_mul_of_nonneg_right h (Rat.natCast_nonneg (a:=U.errors b))
    have a := Rat.mul_le_mul_of_nonneg_left t (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤16) θ0)
    simp only [Rat.natCast_mul,Rat.natCast_ofNat]
    have z0 := Rat.natCast_nonneg (a:=U.errors b)
    grind only
  have Bn : B≤N := by
    have hb : b≤hostOrder b := by unfold hostOrder;omega
    exact Rat.natCast_le_natCast.mpr hb
  have θN0 := Rat.mul_nonneg θ0 N0
  have εa := Rat.mul_le_mul_of_nonneg_right ε (Rat.le_of_lt (Rat.inv_pos.mpr b0))
  have εb : s.ε*B⁻¹≤θ*N := by
    have V := Rat.mul_inv_cancel B (Rat.ne_of_gt b0)
    change s.ε*B⁻¹≤θ*(B*N)*B⁻¹ at εa
    grind only
  have ηN := Rat.mul_le_mul_of_nonneg_right η N0
  have ηB := Rat.mul_le_mul_of_nonneg_right η B0
  have θB := Rat.mul_le_mul_of_nonneg_left Bn θ0
  have ΔN := Rat.mul_le_mul_of_nonneg_right Δ N0
  refine ⟨⟨u0,by grind only⟩,?_,?_⟩
  · unfold forecastError
    change 2*(N*s.η+(s.z+s.z))+4*s.ε*B⁻¹+(u+u)+2*s.jerr≤
      (((4*(U.errors b):Nat):Rat))-2*s.Δ*N
    grind only
  · change B*(8*s.η)+s.z+8*(s.z+1)≤tolerance b U.K-s.Δ*N
    have e : B*(8*s.η)=8*(s.η*B) := by grind only
    rw [e]
    have q := Rat.le_trans ηB θB
    have z' : s.z≤θ*N := z
    have d : s.Δ*N≤θ*N := ΔN
    have e8 := Rat.mul_le_mul_of_nonneg_left q (by decide +kernel : (0:Rat)≤8)
    have zadd : s.z+1≤θ*N+1 := Rat.add_le_add_right.mpr z'
    have z8 := Rat.mul_le_mul_of_nonneg_left zadd
      (by decide +kernel : (0:Rat)≤8)
    have x := rat_add_le (rat_add_le (rat_add_le e8 z') z8) d
    have h : 8*(θ*N)+θ*N+8*(θ*N+1)+θ*N≤20*θ*N := by
      have v : 8≤θ*N := rθ
      grind only
    have y := Rat.le_trans (Rat.le_trans x h) calcP
    exact Rat.le_sub_iff.mpr y

end BHPT.PathCase.StageG.Orders
