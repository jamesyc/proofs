module
public import BHPT.EdgeSkeleton

@[expose] public section

/-! Register all physical pin fares on the same frozen stock as
the existing source, old-degree and marked-parent tests. -/
namespace BHPT.AtomPrep.PinMerge.SeatPlan
open PinColor Coins Nibble FamilyAnchorState NativeAnchorRun AtomDecomposition Decomp
open PinSample FrozenHubCopies
variable {v g K c w q : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}
    (S : SeatPlan R v) {home : List (HubPlacement v g)} {r : Nat}
    (Q : BulkGround (rosterHome home) r) (P : BulkPaint v g c) (I : BulkInk c)
    (st : BulkStatus v g) (σ : BulkTape v g c)
    {α ρ τ : Rat}
    {limit : Fin g→Nat} (cost : D.Costed w v limit) (dom : D.Recrop U)
    (supply : InkSupply P I Q ρ) (pos : 0<ρ) (α0 : 0≤α) (rate : (v:Rat)*S.p≤α)

include cost dom supply pos α0 rate in
theorem pin_under (y z : Fin v) :
    Scaffold.Under (BulkBoard.preAnchorArrivalFare Q P I st σ S y z)
      (U.tariff []) (ρ⁻¹*α) := by
  intro i x
  have u := S.pre_anchor_source_bound cost dom α0 rate y z i x
  have t := posted_slot_bound Q P I st σ supply pos i y
  refine ⟨Rat.mul_nonneg t.1 u.1,?_⟩
  have m := Rat.mul_le_mul_of_nonneg_right t.2 u.1
  have n := Rat.mul_le_mul_of_nonneg_left u.2 (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  unfold BulkBoard.preAnchorArrivalFare tariff
  grind

variable (X : U.Scaffold v) {Z : List (Fin v)} {r₀ : Nat}
    (B : FrozenHubCopies X.hub (X.actualPinPool Z r₀))
    (low : B.DriftBasis (X.pinRow (U.tariff [])) q)
    (price : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (τ0 : 0<τ) (large : sparseCut 4 (5*K) q τ (ρ⁻¹*α)≤v)

noncomputable def pairPinAlarm (f : Edge v) : PinSample.Alarm B.stock :=
  Scaffold.tipAlarm f X B low price (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr pos)) α0)
    (S.pin_under Q P I st σ cost dom supply pos α0 rate f.low f.high)
    (S.pin_under Q P I st σ cost dom supply pos α0 rate f.high f.low) τ0 large

noncomputable def pairPinMenu : List (PinSample.Alarm B.stock) :=
  (Edge.complete v).map (S.pairPinAlarm Q P I st σ cost dom supply pos α0 rate X B low price τ0 large)

/-- Allocate at most a quarter, leaving 13/32 of extra pin budget
when joined to the existing native degree, retention, mark and source tests. -/
theorem pair_pin_fee (v2 : 2≤v) :
    ((S.pairPinMenu Q P I st σ cost dom supply pos α0 rate X B low price τ0 large).map
      PinSample.Alarm.cost).sum<1/4 := by
  have k : Edge.capacity v≤v^4 := by
    have cap := Edge.twice_capacity v
    have a := Nat.mul_le_mul_left v (Nat.sub_le v 1)
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by omega : 0<v) (by decide : 2≤4))
    rw [Nat.pow_two]
    omega
  have h := dyadic_union_budget v 4 (Edge.capacity v) v2 k
  simp only [pairPinMenu,pairPinAlarm,Scaffold.tipAlarm,List.map_map,Function.comp_def,
    rat_sum_const,Edge.length_complete,BulkPulse.fee,Rat.div_def]
  simp only [dyadicLoss,Rat.div_def] at h
  grind

variable {O : Fin g→List (Fin v)} {E : List (Edge v)}
    (A : NativeAnchorState D v O E)
    (empty : ∀ i,(A.cur.A i).1=0) (same : ∀ i,(D i).old=(U i).old)
    {L : List (List B.Copy)} (paid : Joint B.stock L)
    (stay : X.extendsOld (B.allocation paid) A.cur.label)
    (pass : ∀ a∈S.pairPinMenu Q P I st σ cost dom supply pos α0 rate X B low price τ0 large,
      a.signal L=false)

noncomputable def pairProbe (f : Edge v) : Scaffold.Coefficient F v :=
  Scaffold.tipPair f (BulkBoard.preAnchorArrivalFare Q P I st σ S f.low f.high)
    (BulkBoard.preAnchorArrivalFare Q P I st σ S f.high f.low)

include empty same stay pass in
theorem pair_pin_paid (f : Edge v) :
    (v:Rat)⁻¹*(A.cur.realizedFare (BulkBoard.preAnchorArrivalFare Q P I st σ S f.low f.high) f.high+
      A.cur.realizedFare (BulkBoard.preAnchorArrivalFare Q P I st σ S f.high f.low) f.low) <
    X.skelScore (S.pairProbe Q P I st σ f)+X.forecast B (S.pairProbe Q P I st σ f)+τ := by
  have alarm := pass _ (List.mem_map_of_mem (f:=S.pairPinAlarm Q P I st σ cost dom supply pos
    α0 rate X B low price τ0 large) (Edge.mem_complete f))
  exact Scaffold.pair_at_old_upper f X A.cur empty same B low price
    (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr pos)) α0)
    (S.pin_under Q P I st σ cost dom supply pos α0 rate f.low f.high)
    (S.pin_under Q P I st σ cost dom supply pos α0 rate f.high f.low) τ0 large paid stay alarm

end BHPT.AtomPrep.PinMerge.SeatPlan
