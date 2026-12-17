module
public import BHPT.PhysicalCaptureScale

@[expose] public section

/-! Absolute capture of every allowed mask by the revealed anchor tape.
Only the actual starting labels are counted on the initial side. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open PinMerge Coins Nibble AtomDecomposition SmallMenu
variable {g K v k e w C : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : D.Sound}
    {A Z : NativeAnchorState D v O E} {W : List (Fin g)} {L : Fin g→Nat}
    (run : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (dom : D.Recrop U) (cost : U.Costed w v L) (valid : U.NoHubPredecessor)
    (fit : ∀ i,(F i).order≤v) (few : g≤2*v) (v0 : 0<v)
    (p0 : 0≤p) (rate : (v:Rat)*p≤(C:Rat)) (mask : 4*2^e*k*C≤v)

noncomputable def screenAlarm (t : Ticket v k) : run.Alarm where
  fail Y _ := decide (A.cur.measuredWeight (U.tariff t.val.1) t.val.2+
    screenLimit v e≤Y.cur.measuredWeight (U.tariff t.val.1) t.val.2)
  cost := screenFee v e
  upper := by
    have fee := row_mass t cost valid fit
    have h := scheduled_width W dom fee
    obtain ⟨s0,price,bound⟩ := screen_step v0
    have tot := BulkPulse.scheduled_total run bal dom (U.tariff t.val.1)
    have bill := Nat.le_trans tot (Nat.le_trans (mass_le fee) (screen_total (e:=e) few))
    apply screen_rare
    exact run.actual_weighted_dyadic_tail bal (U.tariff t.val.1) t.val.2 p0 _ s0
      (fun b y=>bound b (h b y)) (48*v) (48*v*2^e) (screenBase v e) (screenBits v e)
      (screenLimit v e) (by rw [price];exact Rat.le_refl)
      (screen_fall v0 rate mask (small (tested.mp t.property).2)) bill (Nat.le_refl _)

noncomputable def screenAlarms : List run.Alarm :=
  (tests v k).attach.map (run.screenAlarm bal dom cost valid fit few v0 p0 rate mask)

local notation "alarms" => run.screenAlarms bal dom cost valid fit few v0 p0 rate mask

theorem screen_alarm_cost (h : Screen v k e) :
    ((alarms).map Alarm.cost).sum<1/64 := by
  rw [screenAlarms,List.map_map]
  change ((tests v k).attach.map fun _=>screenFee v e).sum<1/64
  rw [rat_sum_const]
  exact h.fee

theorem screen_alarm_pass {Y : NativeAnchorState D v O E} {tr : Trace v}
    (hit : run.Reaches Y tr) (paid : ∀ a∈alarms,a.fail Y tr=false)
    {q : Nat} (prev : ∀ t∈tests v k,A.cur.measuredWeight (U.tariff t.1) t.2≤q) :
    U.SmallCapture k (q+screenLimit v e) Y.cur.label := by
  intro t ht
  have a := paid _ (List.mem_map.mpr ⟨⟨t,ht⟩,List.mem_attach _ _,rfl⟩)
  have m : Y.cur.measuredWeight (U.tariff t.1) t.2 <
      A.cur.measuredWeight (U.tariff t.1) t.2+screenLimit v e :=
    Nat.lt_of_not_ge (of_decide_eq_false a)
  have h := Nat.le_trans (Nat.le_of_lt m) (Nat.add_le_add_right (prev t ht) _)
  apply Nat.le_trans _ h
  apply Nat.le_of_eq
  unfold mass measuredWeight
  apply congrArg Series
  funext i
  rw [measuredRow,Y.cur.full_placed (hit.length_done run).2,dom.anchors]
  rfl

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
