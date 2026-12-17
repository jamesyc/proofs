module
public import BHPT.DirectBank

@[expose] public section

/-! A menu over unordered physical edges only. These rows and their
tolls use the posted tape and roster, not the successful board. -/
namespace BHPT.AtomPrep.PinMerge.SeatPlan
open PinColor Coins Nibble FamilyAnchorState NativeAnchorRun AtomDecomposition Decomp BulkSnapshot
variable {v g K c t w B : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}
    (S : SeatPlan R v) {home : List (HubPlacement v g)} {r : Nat}
    (Q : BulkGround (rosterHome home) r) (P : BulkPaint v g c) (I : BulkInk c)
    (st : BulkStatus v g) (σ : BulkTape v g c)
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p C α ρ τ : Rat} {good : D.Sound} {A : NativeAnchorState D v O E} {W : List (Fin g)}
    (N : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    {limit L : Fin g→Nat} (cost : D.Costed w v limit) (base : U.Costed t v L) (dom : D.Recrop U)
    (supply : InkSupply P I Q ρ) (pos : 0<ρ) (α0 : 0≤α) (rate : (v:Rat)*S.p≤α)
    (T : AnchorTags v g) (bound : T.Bounded C) (k : Nat)
    (fit : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48) (τ0 : 0<τ)
    (large : nativeSignedCutoff 4 τ (BulkPulse.levy 24 48 (2*(ρ⁻¹*α*C^3)))≤v)

noncomputable def predecessorAlarm (e : Edge v) : N.Alarm :=
  directNotice base dom home T bound (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr pos)) α0)
    (S.pin_under Q P I st σ cost dom supply pos α0 rate e.low e.high)
    (S.pin_under Q P I st σ cost dom supply pos α0 rate e.high e.low) N bal fit τ0 large k e

noncomputable def predecessorMenu : List N.Alarm :=
  (Edge.complete v).map (S.predecessorAlarm Q P I st σ N bal cost base dom supply
    pos α0 rate T bound k fit τ0 large)

theorem predecessor_menu_fee (v2 : 2≤v) :
    ((S.predecessorMenu Q P I st σ N bal cost base dom supply pos α0 rate T bound k fit τ0 large).map
      Alarm.cost).sum<1/16 := by
  have c := Edge.twice_capacity v
  have b := Nat.mul_le_mul_left v (Nat.sub_le v 1)
  have n : 4*Edge.capacity v≤v^4 := by
    rw [show 4=2+2 from rfl,Nat.pow_add,Nat.pow_two]
    have h : 4≤v*v := Nat.le_trans (by decide : 4≤2*2) (Nat.mul_le_mul v2 v2)
    exact Nat.mul_le_mul h (by omega)
  have h := dyadic_union_budget v 4 (4*Edge.capacity v) v2 n
  rw [Rat.natCast_mul,Rat.natCast_ofNat,dyadicLoss] at h
  simp only [predecessorMenu,predecessorAlarm,directNotice,List.map_map,Function.comp_def,
    rat_sum_const,Edge.length_complete,BulkPulse.fee,Rat.div_def]
  simp only [Rat.div_def] at h
  grind

theorem predecessor_menu_paid {Z : NativeAnchorState D v O E} {tr : Trace v}
    (pass : ∀ a∈S.predecessorMenu Q P I st σ N bal cost base dom supply pos α0 rate T bound
        k fit τ0 large, a.fail Z tr=false)
    (e : Edge v) :
    rawResidual (pricedPulse D home T k e.high
      (BulkBoard.preAnchorArrivalFare Q P I st σ S e.low e.high)) N tr+
    rawResidual (pricedPulse D home T k e.low
      (BulkBoard.preAnchorArrivalFare Q P I st σ S e.high e.low)) N tr≤τ := by
  have tok := pass _ (List.mem_map_of_mem (f:=S.predecessorAlarm Q P I st σ N bal cost base dom supply
    pos α0 rate T bound k fit τ0 large) (Edge.mem_complete e))
  rw [←direct_residual_add]
  exact Rat.le_of_lt (Rat.not_le.mp (of_decide_eq_false tok))

noncomputable def pairBank (A : NativeAnchorState D v O E) (T : AnchorTags v g)
    (e : Edge v) : Rat :=
  let a := BulkBoard.preAnchorArrivalFare Q P I st σ S e.low e.high
  let b := BulkBoard.preAnchorArrivalFare Q P I st σ S e.high e.low
  (v:Rat)*(A.cur.realizedFare a e.high+A.cur.realizedFare b e.low) +
    (banked A T e.high a+banked A T e.low b)

end BHPT.AtomPrep.PinMerge.SeatPlan
