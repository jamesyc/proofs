module
public import BHPT.PathProgramLiteralMarketFinish
public import BHPT.PathProgramUnifiedPrices

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG CPanel PinColor PinMerge Coins Nibble TerminalMoments RawThin
variable {g n c h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c (pathSeed c) h} {ζ ε π : Rat}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
local notation "N" => (hostOrder n)
local notation "V" => (N:Rat)

def pathPostGoal (U : Orders c (pathSeed c) h) : Rat :=
  min U.hallTick (min (U.rawCTick/2) (pathRoadFloor U))

theorem pathPostGoal_pos (U : Orders c (pathSeed c) h) : 0<pathPostGoal U := by
  have h := U.hall_tick_pos
  have r := launch_road_floor_pos U
  have e := Rat.mul_pos U.rawCTick_pos (Rat.inv_pos.mpr (by decide +kernel : (0:Rat)<2))
  unfold pathPostGoal
  rw [Rat.min_def,Rat.min_def]
  split <;> try split <;> assumption

def pathLiteralCOrder (U : Orders c (pathSeed c) h) : Nat :=
  U.p2LiteralCutoff + U.hallSize + 33^4 + (400*(2*U.f))^2 + (400*pathRoadDen U)^2 +
    natCeil (200/U.rawCTick)

theorem path_literal_C_price {z : Rat} (clock : 128*z≤pathPostGoal U)
    (big : pathLiteralCOrder U≤n) :
    let ξ := 64*z*V
    let e := 128*z*V
    ξ≤pathRoadFloor U*V ∧ max ξ e≤U.hallTick*V ∧
      max (ξ+1) e+100≤U.rawCTick*V := by
  intro ξ e
  have J : pathPostGoal U≤U.hallTick ∧ pathPostGoal U≤U.rawCTick/2 ∧ pathPostGoal U≤pathRoadFloor U := by
    unfold pathPostGoal
    rw [Rat.min_def,Rat.min_def]
    split <;> split <;> grind only
  have c := Rat.mul_le_mul_of_nonneg_right clock (Rat.natCast_nonneg (a:=N))
  have h := Rat.mul_le_mul_of_nonneg_right J.1 (Rat.natCast_nonneg (a:=N))
  have r := Rat.mul_le_mul_of_nonneg_right J.2.2 (Rat.natCast_nonneg (a:=N))
  have q := Rat.mul_le_mul_of_nonneg_right J.2.1 (Rat.natCast_nonneg (a:=N))
  have z0 := U.rawCTick_pos
  have host : natCeil (200/U.rawCTick)≤N := by unfold pathLiteralCOrder hostOrder at *;omega
  have d := Rat.le_trans (natCeil_between (200/U.rawCTick)
    (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt (Rat.inv_pos.mpr z0)))).1
    (Rat.natCast_le_natCast.mpr host)
  have d' := Rat.mul_le_mul_of_nonneg_right d (Rat.le_of_lt z0)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt z0),Rat.mul_comm V] at d'
  have a : ξ*2=e := by unfold ξ e;grind only
  have q' : (U.rawCTick/2)*V=(U.rawCTick*V)/2 := by
    simp only [Rat.div_def];grind only
  rw [q'] at q
  have c0 : (0:Rat)≤pathRoadFloor U*V :=
    Rat.mul_nonneg (Rat.le_of_lt (launch_road_floor_pos U)) Rat.natCast_nonneg
  have h0 := Rat.mul_nonneg (Rat.le_of_lt U.hall_tick_pos) (Rat.natCast_nonneg (a:=N))
  refine ⟨by grind only,?_,?_⟩
  · rw [Rat.max_def];split <;> grind only
  · rw [Rat.max_def];split <;> grind only

set_option maxHeartbeats 14000000 in
theorem finish_paid_market_at_order {I J : Exterior A.C n} (same : J.image=I.image)
    (o : Fin N) (raw : Fin g→Fin N→Bool) {z : Rat}
    (market : RawThin.BMarket J.residual raw A.rows.first A.rows.second A.rows.third
      (pathRatio U n) (fun i=>(A.quota i:Rat)/V) (64*z*V))
    (reads : EndpointReads A J raw (pathRatio U n) (128*z*V))
    (seat : ∀ i,baseSeat U≤(A.quota i:Rat)/V)
    (budget : BudgetB J) (closed : ∀ i x,¬(A.C i).cutInterior x→raw i (J.image i x)=false)
    (rows : g≤2*N) (c0 : 0<c)
    (cap : ∀ x y : Fin N,x≠y→(tickets A.C).countP (actualPairHit I x y)≤fourthUp N+11)
    (clock : 128*z≤pathPostGoal U) (big : pathLiteralCOrder U≤n) :
    Nonempty (PaidCrops J) := by
  have fee := path_literal_C_price (n:=n) clock big
  have b := big
  unfold pathLiteralCOrder at b
  exact A.finish_from_actual_market same o raw market reads (fun _=>rfl) seat budget closed rows c0 cap
    (by unfold hostOrder;omega) (by unfold hostOrder;omega) (by unfold hostOrder;omega)
    fee.1 (by unfold hostOrder;omega) fee.2.1 (by omega) fee.2.2

end BHPT.AtomPrep.Parity.PathOpening
