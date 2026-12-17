module
public import BHPT.TerminalPhysicalDyadic

@[expose] public section

/-! Joint fluctuation alarms for the whole physical menu. They are issued
from the original source tariff on the actual painted tape before the first
new-anchor draw, not from an assumed successful terminal board. -/
namespace BHPT.AtomPrep.PinMerge.SeatPlan
open PinColor Coins Nibble FamilyAnchorState NativeAnchorRun AtomDecomposition Decomp
variable {v g K c w B : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}
    (S : SeatPlan R v) {home : List (HubPlacement v g)} {r : Nat}
    (Q : BulkGround (rosterHome home) r) (P : BulkPaint v g c) (I : BulkInk c)
    (st : BulkStatus v g) (σ : BulkTape v g c)
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p α ρ τ : Rat} {good : D.Sound} {A : NativeAnchorState D v O E} {W : List (Fin g)}
    (N : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    {limit : Fin g→Nat} (cost : D.Costed w v limit) (dom : D.Recrop U)
    (supply : InkSupply P I Q ρ) (pos : 0<ρ) (α0 : 0≤α) (rate : (v:Rat)*S.p≤α)

include supply pos in
theorem posted_slot_bound (i : Fin g) (y : Fin v) :
    0≤postedSlot P I.ordinarySlot Q st σ i y ∧
      postedSlot P I.ordinarySlot Q st σ i y≤ρ⁻¹ := by
  classical
  unfold postedSlot
  split
  · rename_i ok
    exact rawFactor_price _ _ pos (supply.fresh i y (ok.1 y (by simp)) _ (.inl rfl))
  exact ⟨Rat.le_refl,Rat.le_of_lt (Rat.inv_pos.mpr pos)⟩

include cost dom α0 rate in
theorem pre_anchor_source_bound (y z : Fin v) (i : Fin g) (x : Fin (F i).order) :
    let q := fun a => (v:Rat)*(S.law a).forward z y
    0≤BulkBoard.priceAt R q i x ∧ BulkBoard.priceAt R q i x≤(U.fixedTest i [] x:Rat)*α := by
  intro q
  have small (a) (m : a∈D.atGuest i) : 1≤D.allowance i a := by
    let l := fun (i : Fin g) (_ : Fin (F i).order) => y
    let T := R.table l (fun _ _=>true) (fun _=>true) a
    have unit := DegreeLedger.sum_map_le (List.finRange T.free) (fun _ => 1)
      T.siteWeight (fun _ _ => Nat.le_add_right 1 _)
    rw [DegreeLedger.sum_map_const,Nat.one_mul,List.length_finRange] at unit
    exact Nat.le_trans (R.free_pos l (fun _ _=>true) (fun _=>true) a)
      (Nat.le_trans unit (D.allowance_actual R _ _ _ m))
  have n (a) : 0≤q a := Rat.mul_nonneg Rat.natCast_nonneg (forward_nonneg _ _ _)
  refine ⟨BulkBoard.post_above q n i x,
    (dom.post_one cost R i .primary [] (fun a _=>q a) (fun _=>1) small α α0 ?_ x).2⟩
  intro a _ _ _
  rw [Rat.natCast_ofNat,Rat.one_mul]
  have h : (S.law a).forward z y≤S.p := (S.trials a).transition true z y
  exact ⟨by have l := n a;grind,Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h Rat.natCast_nonneg) rate⟩

include cost dom supply pos α0 rate in
theorem pre_anchor_jump (y z : Fin v) (Z : NativeAnchorState D v O E) (i : Fin g) :
    let a := nextFare (BulkBoard.preAnchorArrivalFare Q P I st σ S y z) Z i
    0≤a ∧ a≤ρ⁻¹*α*(nextSourcePrice (U.tariff []) Z i:Rat) := by
  dsimp only [nextFare,nextSourcePrice]
  split
  · rename_i h
    have fare := S.pre_anchor_source_bound cost dom α0 rate y z i ((D i).current (Z.cur.A i).1 h)
    have slot := posted_slot_bound Q P I st σ supply pos i y
    unfold BulkBoard.preAnchorArrivalFare
    refine ⟨Rat.mul_nonneg slot.1 fare.1,?_⟩
    have a := Rat.mul_le_mul_of_nonneg_right slot.2 fare.1
    have b := Rat.mul_le_mul_of_nonneg_left fare.2 (Rat.le_of_lt (Rat.inv_pos.mpr pos))
    unfold tariff
    grind
  rw [Rat.natCast_ofNat,Rat.mul_zero]
  exact ⟨Rat.le_refl,Rat.le_refl⟩

variable (price : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (τ0 : 0<τ) (p0 : 0≤p) (rateP : (v:Rat)*p≤(B:Rat))
    (large : nativeSignedCutoff 4 τ (pairCharge (5*K) B (ρ⁻¹*α))≤v)

noncomputable def edgeAlarm (f : Edge v) : N.Alarm where
  fail _ tr := decide ((v:Rat)*τ≤S.pairNoise Q P I st σ N f tr)
  cost := BulkPulse.fee v 4
  upper := by
    have tail := N.dyadic_two_host bal dom price (Rat.mul_nonneg
      (Rat.le_of_lt (Rat.inv_pos.mpr pos)) α0) τ0 p0 rateP large f.high f.low
      f.low_ne_high.symm _ _
      (S.pre_anchor_jump Q P I st σ cost dom supply pos α0 rate f.low f.high)
      (S.pre_anchor_jump Q P I st σ cost dom supply pos α0 rate f.high f.low)
    have d : 0<(2:Rat)^dyadicOrder v 4 := Rat.pow_pos (by decide)
    apply Rat.le_of_mul_le_mul_right _ d
    rw [BulkPulse.fee,Rat.div_mul_cancel (Rat.ne_of_gt d),Rat.mul_comm]
    exact tail

noncomputable def edgeMenu : List N.Alarm :=
  (Edge.complete v).map (S.edgeAlarm Q P I st σ N bal cost dom supply pos α0 rate price τ0 p0 rateP large)

theorem edge_menu_pass {Z : NativeAnchorState D v O E} {tr : Trace v}
    (hit : ∀ a∈S.edgeMenu Q P I st σ N bal cost dom supply pos α0 rate price τ0 p0 rateP large,
      a.fail Z tr=false) (f : Edge v) :
    S.pairNoise Q P I st σ N f tr ≤ (v:Rat)*τ := by
  have h := hit _ (List.mem_map_of_mem (f:=S.edgeAlarm Q P I st σ N bal cost dom supply
    pos α0 rate price τ0 p0 rateP large) (Edge.mem_complete f))
  exact Rat.le_of_lt (Rat.not_le.mp (of_decide_eq_false h))

private theorem edge_menu_cost (n : Nat) (n2 : 2≤n) :
    (Edge.capacity n:Rat)*BulkPulse.fee n 4 < 1/16 := by
  have c := Edge.twice_capacity n
  have b := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  have k : 4*Edge.capacity n≤n^4 := by
    rw [show 4=2+2 from rfl,Nat.pow_add,Nat.pow_two]
    have h : 4≤n*n := Nat.le_trans (by decide : 4≤2*2) (Nat.mul_le_mul n2 n2)
    exact Nat.mul_le_mul h (by omega)
  have h := dyadic_union_budget n 4 (4*Edge.capacity n) n2 k
  rw [Rat.natCast_mul,Rat.natCast_ofNat,dyadicLoss] at h
  unfold BulkPulse.fee
  simp only [Rat.div_def] at h ⊢
  grind

theorem edge_menu_fee :
    ((S.edgeMenu Q P I st σ N bal cost dom supply pos α0 rate price τ0 p0 rateP large).map
      Alarm.cost).sum < 1/16 := by
  have lv := (native_log_room _ _ _ _ large).1
  have v2 : 2≤v := by
    have n := price.unit_pos
    have l := (Nat.le_log2 (show v≠0 from Nat.ne_of_gt n) (k:=1)).mp (by omega)
    exact l
  simp only [edgeMenu,List.map_map,Function.comp_def,edgeAlarm,rat_sum_const,Edge.length_complete]
  exact edge_menu_cost v v2

end BHPT.AtomPrep.PinMerge.SeatPlan
