module
public import BHPT.PathCOddHallMarket
public import BHPT.PathEFReserveSchedule

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPrecharge TerminalMoments CPanel
variable {c d h b : Nat} (U : Orders c d h)

def Orders.hallPathFloor : Rat := (4*((U.v:Rat)*(U.v:Rat)))⁻¹
def Orders.hallGuestFloor : Rat := U.freeFloor*U.freeFloor/(4*(U.v:Rat))
def Orders.hallTick : Rat :=
  min (U.hallPathFloor/16)
    (min (hallGamma U.freeFloor*U.hallPathFloor*(U.freeFloor*U.freeFloor)) (U.hallGuestFloor/4))
def Orders.hallPinTick : Rat := hallEps U.freeFloor U.hallPathFloor
def Orders.hallSize : Nat :=
  max (hallDrawCut U.hallPinTick)
    (max (natCeil U.hallPinTick⁻¹)
      (1+natCeil (4/(hallGamma U.freeFloor*(U.freeFloor^3*U.hallPathFloor^2)))))

theorem Orders.hall_floor_pos : 0<U.hallPathFloor ∧ 0<U.freeFloor := by
  have v := Rat.natCast_pos.mpr U.positive.2.1
  have u := Rat.natCast_pos.mpr U.positive.1
  exact ⟨Rat.inv_pos.mpr (Rat.mul_pos (by decide +kernel) (Rat.mul_pos v v)),
    Rat.mul_pos (by decide +kernel) (Rat.inv_pos.mpr (Rat.mul_pos (by decide +kernel) u))⟩

theorem Orders.hall_density_floor (big : U.threshold≤b) : U.hallPathFloor≤U.physicalDensity b := by
  have v := Rat.natCast_pos.mpr U.positive.2.1
  have vp : 0<4*((U.v:Rat)*(U.v:Rat)) := Rat.mul_pos (by decide +kernel) (Rat.mul_pos v v)
  have H := U.physicalDensity_floor big
  apply Rat.le_of_mul_le_mul_left _ vp
  rwa [Orders.hallPathFloor,Rat.mul_inv_cancel _ (Rat.ne_of_gt vp)]

theorem Orders.hall_tick_pos : 0<U.hallTick := by
  have ⟨d0,u0⟩ := U.hall_floor_pos
  have v0 := Rat.natCast_pos.mpr U.positive.2.1
  have A := Rat.mul_pos d0 (by decide +kernel : (0:Rat)<16⁻¹)
  have g : 0<hallGamma U.freeFloor := Rat.mul_pos u0 (by decide +kernel)
  have B := Rat.mul_pos (Rat.mul_pos g d0) (Rat.mul_pos u0 u0)
  have C : 0<U.hallGuestFloor/4 := Rat.mul_pos
    (Rat.mul_pos (Rat.mul_pos u0 u0) (Rat.inv_pos.mpr (Rat.mul_pos (by decide +kernel) v0)))
    (by decide +kernel)
  unfold Orders.hallTick
  rw [Rat.min_def,Rat.min_def]
  split <;> (try split) <;> assumption

theorem Orders.hall_strength (big : U.threshold≤b) :
    U.hallTick≤U.physicalDensity b/16 ∧
    U.hallTick≤hallGamma U.freeFloor*U.physicalDensity b*(U.freeFloor*U.freeFloor) := by
  have ⟨d0,u0⟩ := U.hall_floor_pos
  have g : 0≤hallGamma U.freeFloor := Rat.mul_nonneg (Rat.le_of_lt u0) (by decide +kernel)
  have f := U.hall_density_floor big
  have A := Rat.mul_le_mul_of_nonneg_right f (by decide +kernel : (0:Rat)≤16⁻¹)
  have w := Rat.mul_nonneg (Rat.le_of_lt u0) (Rat.le_of_lt u0)
  have B := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left f g) w
  unfold Orders.hallTick
  rw [Rat.min_def,Rat.min_def]
  split <;> (try split) <;> simp only [Rat.div_def] at * <;> grind only

theorem Orders.hall_orders (big : U.threshold≤b) {u : Rat} (lo : U.freeFloor≤u) :
    3*(U.physicalDensity b*(hostOrder b:Rat))≤u*(U.short b:Rat) ∧
    U.hallGuestFloor*(hostOrder b:Rat)≤u*u*(U.short b:Rat) ∧
    2*((U.short b*U.rows b+U.middle b*U.rows b+U.long b*U.long b:Nat):Rat)/(hostOrder b:Rat)≤
      U.physicalDensity b*(hostOrder b:Rat)/7 := by
  let N := (hostOrder b:Rat)
  let V := (U.v:Rat)
  let R := (U.rows b:Rat)
  let S := (U.short b:Rat)
  let E := (U.pathEdges b:Rat)
  let P := U.physicalDensity b*N
  let w := (U.u:Rat)
  let δ := U.freeFloor
  have b0n : 0<b := by have h := (U.slots big).2.2.2.2.2;omega
  have b0 := Rat.natCast_pos.mpr b0n
  have N0 : 0<N := Rat.natCast_pos.mpr (Nat.succ_pos _)
  have V0 : 0<V := Rat.natCast_pos.mpr U.positive.2.1
  have R0 : 0≤R := Rat.natCast_nonneg
  have S0 : 0≤S := Rat.natCast_nonneg
  have d0 := U.hall_floor_pos.2
  have u0 : 0≤u := Rat.le_trans (Rat.le_of_lt d0) lo
  have dp := U.freeFloor_normalized
  change 2*w*δ=1 at dp
  have eq : P*(b:Rat)=E := by
    unfold P N
    rw [Rat.mul_assoc,←Rat.natCast_mul,Nat.mul_comm (hostOrder b) b]
    change U.physicalDensity b*(hostBudget b:Rat)=E
    exact ratio_value (Nat.mul_pos b0n (Nat.succ_pos _))
  have budget : R*V≤N := by
    unfold R V N Orders.rows
    exact_mod_cast Nat.div_mul_le_self (hostOrder b) U.v
  have N3 : N≤3*(b:Rat) := by
    unfold N
    exact_mod_cast (show hostOrder b≤3*b by unfold hostOrder;omega)
  have row := Rat.natCast_le_natCast.mpr (U.row_sizes big).2.2.2.1
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at row
  change R≤2*S at row
  have edge := Rat.natCast_le_natCast.mpr (U.edge_prices big).2
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at edge
  change E≤11*(R*R) at edge
  have EV : E*V≤33*R*(b:Rat) := by
    have s := Rat.mul_le_mul_of_nonneg_right edge (Rat.le_of_lt V0)
    have t := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans budget N3)
      (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤11) R0)
    grind only
  have pV : P*V≤33*R := by
    apply Rat.le_of_mul_le_mul_right _ b0
    rw [Rat.mul_assoc, Rat.mul_comm V (b:Rat), ←Rat.mul_assoc,eq]
    exact EV
  have vL := Rat.natCast_le_natCast.mpr U.monotone.1
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at vL
  change 400*w≤V at vL
  have vδ := Rat.mul_le_mul_of_nonneg_right vL (Rat.le_of_lt d0)
  have vD : 198≤V*δ := by grind only
  have k := Rat.mul_le_mul_of_nonneg_left vD R0
  have ll := Rat.mul_le_mul_of_nonneg_left row (Rat.mul_nonneg (Rat.le_of_lt V0) (Rat.le_of_lt d0))
  have uu := Rat.mul_le_mul_of_nonneg_right lo (Rat.mul_nonneg S0 (Rat.le_of_lt V0))
  refine ⟨?_,?_,?_⟩
  · apply Rat.le_of_mul_le_mul_right _ V0
    grind only
  · have s := (U.stocks big).duties
    rw [(U.row_sizes big).2.2.2.2.2] at s
    have r := Rat.natCast_le_natCast.mpr s
    simp only [Rat.natCast_mul,Rat.natCast_ofNat] at r
    change N≤2*V*R at r
    have z := Rat.mul_le_mul_of_nonneg_left row (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤2)
      (Rat.le_of_lt V0))
    have N4 : N≤4*V*S := by grind only
    have p := Rat.mul_le_mul_of_nonneg_left N4 (Rat.mul_nonneg (Rat.le_of_lt d0) (Rat.le_of_lt d0))
    have q := Rat.mul_le_mul_of_nonneg_right lo (Rat.le_of_lt d0)
    have r := Rat.mul_le_mul_of_nonneg_left lo u0
    have tu := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans q r)
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤4) (Rat.le_of_lt V0)) S0)
    have den : 0<4*V := Rat.mul_pos (by decide +kernel) V0
    apply Rat.le_of_mul_le_mul_right _ den
    change (δ*δ/(4*V))*N*(4*V)≤_
    rw [Rat.mul_assoc, Rat.mul_comm N (4*V), ←Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt den)]
    grind only
  · let M := ((U.short b*U.rows b+U.middle b*U.rows b+U.long b*U.long b:Nat):Rat)
    have m0 : 0≤M := Rat.natCast_nonneg
    have e : 7*M≤E := by
      unfold M E Orders.pathEdges
      simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
      have tt : 0≤(U.middle b:Rat)*(U.rows b:Rat) := Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
      have ff : 0≤(U.long b:Rat)*(U.long b:Rat) := Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
      grind only
    have two : 2*(b:Rat)≤N := by
      unfold N
      exact_mod_cast (show 2*b≤hostOrder b by unfold hostOrder;omega)
    have h := Rat.mul_le_mul_of_nonneg_right e (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤2)
      (Rat.le_of_lt b0))
    have f := Rat.mul_le_mul_of_nonneg_left two (Rat.natCast_nonneg (a:=U.pathEdges b))
    have j := Rat.le_trans h f
    change 2*M/N≤P/7
    apply Rat.le_of_mul_le_mul_right _ N0
    rw [Rat.div_mul_cancel (Rat.ne_of_gt N0)]
    apply Rat.le_of_mul_le_mul_right _ b0
    apply Rat.le_of_mul_le_mul_right _ (by decide +kernel : (0:Rat)<7)
    have k : P/7*N*(b:Rat)*7=P*(b:Rat)*N := by
      have a := Rat.div_mul_cancel (a:=P) (by decide : (7:Rat)≠0)
      simp only [Rat.div_def] at a ⊢
      grind only
    rw [k,eq]
    grind only

end BHPT.PathCase.StageG
