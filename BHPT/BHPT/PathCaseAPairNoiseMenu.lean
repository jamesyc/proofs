module
public import BHPT.PathCaseAPairArrival
public import BHPT.TerminalPhysicalEdgeMenu

@[expose] public section

/-! Register the P physical pair's one martingale test before the
original anchor run. Its quoted source still comes from the crop. -/
namespace BHPT.AtomPrep.PinMerge.SeatPlan
open PinColor Coins Nibble FamilyAnchorState NativeAnchorRun AtomDecomposition Decomp
variable {v g K c w B : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}
    (S : SeatPlan R v) {home : List (HubPlacement v g)} {r : Nat}
    (Q : BulkGround (rosterHome home) r) (P : BulkPaint v g c) (I : BulkInk c)
    (st : BulkStatus v g) (σ : BulkTape v g c)
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p α ρ τ : Rat} {good : U.Sound} {A : NativeAnchorState U v O E} {W : List (Fin g)}
    (N : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    {limit : Fin g→Nat} (cost : D.Costed w v limit) (dom : D.Recrop U)
    (supply : InkSupply P I Q ρ) (pos : 0<ρ) (α0 : 0≤α) (rate : (v:Rat)*S.p≤α)

include cost dom supply pos α0 rate in
theorem path_pre_anchor_jump (y z : Fin v) (Y : NativeAnchorState U v O E) (i : Fin g) :
    let a := nextFare (BulkBoard.preAnchorArrivalFare Q P I st σ S y z) Y i
    0≤a ∧ a≤ρ⁻¹*α*(nextSourcePrice (U.tariff []) Y i:Rat) := by
  dsimp only [nextFare,nextSourcePrice]
  split
  · rename_i h
    have fare := S.pre_anchor_source_bound cost dom α0 rate y z i ((U i).current (Y.cur.A i).1 h)
    have slot := posted_slot_bound Q P I st σ supply pos i y
    unfold BulkBoard.preAnchorArrivalFare
    refine ⟨Rat.mul_nonneg slot.1 fare.1,?_⟩
    have a := Rat.mul_le_mul_of_nonneg_right slot.2 fare.1
    have b := Rat.mul_le_mul_of_nonneg_left fare.2 (Rat.le_of_lt (Rat.inv_pos.mpr pos))
    unfold tariff
    grind
  rw [Rat.natCast_ofNat,Rat.mul_zero]
  exact ⟨Rat.le_refl,Rat.le_refl⟩

noncomputable def pathAnchorNoise (f : Edge v) (tr : Trace v) :=
  let a := BulkBoard.preAnchorArrivalFare Q P I st σ S f.low f.high
  let b := BulkBoard.preAnchorArrivalFare Q P I st σ S f.high f.low
  rawResidual (twoHostValue f.high f.low (nextFare a) (nextFare b)) N tr

theorem path_anchor_noise_matches (H : BulkBoard R v c) (seat : H.before=S)
    (paint : H.paint=P) (ink : H.ink=I) (status : H.status=st) (tape : H.tape=σ)
    (f : Edge v) (tr : Trace v) :
    H.pathArrivalNoise N f tr=S.pathAnchorNoise H.ground P I st σ N f tr := by
  subst P I st σ
  unfold BulkBoard.pathArrivalNoise pathAnchorNoise
  dsimp only
  rw [H.measured_fare_preanchor S seat,H.measured_fare_preanchor S seat]

variable (price : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (τ0 : 0<τ) (p0 : 0≤p) (rateP : (v:Rat)*p≤(B:Rat))
    (large : nativeSignedCutoff 4 τ (pairCharge (5*K) B (ρ⁻¹*α))≤v)

noncomputable def pathEdgeAlarm (f : Edge v) : N.Alarm where
  fail _ tr := decide ((v:Rat)*τ≤S.pathAnchorNoise Q P I st σ N f tr)
  cost := BulkPulse.fee v 4
  upper := by
    have tail := N.dyadic_two_host bal (show U.Recrop U from
      ⟨fun _=>rfl,fun _=>rfl,fun _=>rfl,fun _ a m=>⟨a,m,List.Subset.refl _,List.Subset.refl _⟩⟩)
      price (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr pos)) α0) τ0 p0 rateP large
      f.high f.low f.low_ne_high.symm _ _
      (S.path_pre_anchor_jump Q P I st σ cost dom supply pos α0 rate f.low f.high)
      (S.path_pre_anchor_jump Q P I st σ cost dom supply pos α0 rate f.high f.low)
    have d : 0<(2:Rat)^dyadicOrder v 4 := Rat.pow_pos (by decide)
    apply Rat.le_of_mul_le_mul_right _ d
    rw [BulkPulse.fee,Rat.div_mul_cancel (Rat.ne_of_gt d),Rat.mul_comm]
    exact tail

noncomputable def pathEdgeMenu : List N.Alarm :=
  (Edge.complete v).map (S.pathEdgeAlarm Q P I st σ N bal cost dom supply pos α0 rate price τ0 p0 rateP large)

theorem path_edge_menu_pass {Z : NativeAnchorState U v O E} {tr : Trace v}
    (hit : ∀ a∈S.pathEdgeMenu Q P I st σ N bal cost dom supply pos α0 rate price τ0 p0 rateP large,
      a.fail Z tr=false) (f : Edge v) :
    S.pathAnchorNoise Q P I st σ N f tr ≤ (v:Rat)*τ := by
  have h := hit _ (List.mem_map_of_mem (f:=S.pathEdgeAlarm Q P I st σ N bal cost dom supply
    pos α0 rate price τ0 p0 rateP large) (Edge.mem_complete f))
  exact Rat.le_of_lt (Rat.not_le.mp (of_decide_eq_false h))

theorem path_edge_menu_fee :
    ((S.pathEdgeMenu Q P I st σ N bal cost dom supply pos α0 rate price τ0 p0 rateP large).map
      Alarm.cost).sum < 1/16 := by
  have lv := (native_log_room _ _ _ _ large).1
  have v2 : 2≤v := by
    have n := price.unit_pos
    have l := (Nat.le_log2 (show v≠0 from Nat.ne_of_gt n) (k:=1)).mp (by omega)
    exact l
  have c := Edge.twice_capacity v
  have x := Nat.mul_le_mul_left v (Nat.sub_le v 1)
  have k : 4*Edge.capacity v≤v^4 := by
    rw [show 4=2+2 from rfl,Nat.pow_add,Nat.pow_two]
    have h : 4≤v*v := Nat.le_trans (by decide : 4≤2*2) (Nat.mul_le_mul v2 v2)
    exact Nat.mul_le_mul h (by omega)
  have h := dyadic_union_budget v 4 (4*Edge.capacity v) v2 k
  rw [Rat.natCast_mul,Rat.natCast_ofNat,dyadicLoss] at h
  simp only [pathEdgeMenu,List.map_map,Function.comp_def,pathEdgeAlarm,rat_sum_const,Edge.length_complete]
  unfold BulkPulse.fee
  simp only [Rat.div_def] at h ⊢
  grind

end BHPT.AtomPrep.PinMerge.SeatPlan
