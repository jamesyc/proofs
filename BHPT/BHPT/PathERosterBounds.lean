module
public import BHPT.PathEClockBase

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
variable {c d k b : Nat} (U : Orders c d k)

def shortSupportInv := 8*((U.v:Rat)*(U.v:Rat))
def shortPinFloor : Rat := (U.shortSupportInv*(2*(U.u:Rat)))⁻¹
def shortCoreFloor : Rat := (U.shortSupportInv*((2*(U.u:Rat))*(2*(U.u:Rat))))⁻¹

theorem original_short_count (large : U.threshold≤b) :
    (hostOrder b:Rat)^2≤U.shortSupportInv*(U.short b*U.rows b:Nat) := by
  have row := (U.stocks large).duties
  rw [(U.row_sizes large).2.2.2.2.2] at row
  have rows := (U.row_sizes large).2.2.2.1
  have p := Nat.mul_le_mul row row
  have q := Nat.mul_le_mul_left (4*(U.v*U.v)) (Nat.mul_le_mul_right (U.rows b) rows)
  have h : hostOrder b*hostOrder b≤8*(U.v*U.v)*(U.short b*U.rows b) := by
    refine Nat.le_trans p ?_
    rw [show (2*U.v*U.rows b)*(2*U.v*U.rows b) =
      (4*(U.v*U.v))*(U.rows b*U.rows b) by rw [show (4:Nat)=2*2 by decide];ac_rfl]
    rw [show 8*(U.v*U.v)*(U.short b*U.rows b) =
      (4*(U.v*U.v))*(2*U.short b*U.rows b) by rw [show (8:Nat)=4*2 by decide];ac_rfl]
    exact q
  unfold shortSupportInv
  simpa only [Rat.natCast_mul,Rat.natCast_ofNat,Rat.pow_succ,Rat.pow_zero,Rat.one_mul] using
    Rat.natCast_le_natCast.mpr h

theorem e_nominal_roster_floors (large : U.threshold≤b) {u : Rat} {Q : GuestScale}
    (ul : U.beforeFree b≤u) (u1 : u≤1)
    (job : Q.jobs=(U.rows b:Rat))
    (mask : Q.Y=(U.short b:Rat)*u^2)
    (ends : Q.Z=2*(U.short b*U.rows b:Nat)/(hostOrder b:Rat)*u) :
    (0≤Q.Y ∧ Q.Y≤(hostOrder b:Rat)) ∧ Q.jobs≤(hostOrder b:Rat) ∧
    U.shortPinFloor*(hostOrder b:Rat)≤Q.Z ∧
    U.shortCoreFloor*(hostOrder b:Rat)^2≤Q.jobs*Q.Y := by
  let N := (hostOrder b:Rat)
  let I := U.shortSupportInv
  let V := 2*(U.u:Rat)
  let T := (U.short b*U.rows b:Nat)
  have np : 0<N := Rat.natCast_pos.mpr (by unfold hostOrder;omega)
  have vv : 0<V := Rat.mul_pos (by decide +kernel) (Rat.natCast_pos.mpr U.positive.1)
  have ii : 0<I := Rat.mul_pos (by decide +kernel) (Rat.mul_pos
    (Rat.natCast_pos.mpr U.positive.2.1) (Rat.natCast_pos.mpr U.positive.2.1))
  have u0 := Rat.le_trans (Rat.le_of_lt (U.beforeFree_pos large)) ul
  have fu := Rat.le_trans (U.beforeFree_lower large) ul
  have flop : 1≤V*u := by
    have p := Rat.mul_le_mul_of_nonneg_left fu (Rat.le_of_lt vv)
    change V*U.freeFloor≤V*u at p
    rwa [U.freeFloor_normalized] at p
  have pow := scale_power_mono (by decide +kernel : (0:Rat)≤1) flop 2
  simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at pow
  have qq : 1≤(V*V)*(u*u) := by grind only
  have sz := U.original_short_count large
  change N^2≤I*(T:Rat) at sz
  rw [show Q.jobs*Q.Y=u^2*(T:Rat) by rw [job,mask]; unfold T; rw [Rat.natCast_mul]; grind only]
  have mass := Rat.natCast_nonneg (a:=T)
  have ss : U.short b≤hostOrder b := Nat.le_trans (Nat.sub_le ..)
    (Nat.le_trans (Nat.sub_le ..) (Nat.div_le_self ..))
  have uf : u^2≤1 := (CPanel.unit_pow ⟨u0,u1⟩ 2).2
  have ma := Rat.mul_le_mul_of_nonneg_left uf (Rat.natCast_nonneg (a:=U.short b))
  refine ⟨⟨by rw [mask]; exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.pow_nonneg u0),
    by rw [mask]; exact Rat.le_trans (by simpa only [Rat.mul_one] using ma) (Rat.natCast_le_natCast.mpr ss)⟩,
    by rw [job];exact Rat.natCast_le_natCast.mpr (Nat.div_le_self ..),?_,?_⟩
  · apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos ii vv)
    change (I*V)⁻¹*N*(I*V)≤_
    have k := Rat.inv_mul_cancel (I*V) (Rat.ne_of_gt (Rat.mul_pos ii vv))
    rw [show (I*V)⁻¹*N*(I*V)=N*((I*V)⁻¹*(I*V)) by grind only,k,Rat.mul_one]
    apply Rat.le_of_mul_le_mul_right _ np
    rw [ends]
    change N*N≤(2*(T:Rat)/N*u)*(I*V)*N
    have ws := Rat.div_mul_cancel (a:=2*(T:Rat)) (Rat.ne_of_gt np)
    have a := Rat.mul_le_mul_of_nonneg_left flop (Rat.mul_nonneg (Rat.le_of_lt ii) mass)
    have a' : (I*(T:Rat))*(V*u)≤2*((I*(T:Rat))*(V*u)) := by
      have v := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt ii) mass)
        (Rat.mul_nonneg (Rat.le_of_lt vv) u0)
      grind only
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at sz
    calc
      _ ≤ I*(T:Rat) := sz
      _ ≤ (I*(T:Rat))*(V*u) := by simpa only [Rat.mul_one] using a
      _ ≤ 2*((I*(T:Rat))*(V*u)) := a'
      _ = ((2*(T:Rat)/N)*N)*u*(I*V) := by rw [ws]; grind only
      _ = _ := by grind only
  · apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos ii (Rat.mul_pos vv vv))
    change (I*(V*V))⁻¹*N^2*(I*(V*V))≤u^2*(T:Rat)*(I*(V*V))
    have k := Rat.inv_mul_cancel (I*(V*V)) (Rat.ne_of_gt (Rat.mul_pos ii (Rat.mul_pos vv vv)))
    rw [show (I*(V*V))⁻¹*N^2*(I*(V*V))=N^2*((I*(V*V))⁻¹*(I*(V*V))) by grind only,k,Rat.mul_one]
    have h := Rat.mul_le_mul_of_nonneg_left qq (Rat.mul_nonneg (Rat.le_of_lt ii) mass)
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at *
    grind only

end BHPT.PathCase.StageG.Orders
