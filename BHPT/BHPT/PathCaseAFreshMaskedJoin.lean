module
public import BHPT.PathCaseANativePairCards

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.SeatPlan
open PinColor Coins Nibble FamilyAnchorState NativeAnchorRun AtomDecomposition Decomp BulkSnapshot
variable {v g K c t w B : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}
    (S : SeatPlan R v) {home : List (HubPlacement v g)} {r : Nat}
    (Q : BulkGround (rosterHome home) r) (P : BulkPaint v g c) (I : BulkInk c)
    (st : BulkStatus v g) (σ : BulkTape v g c)
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p C α ρ τ : Rat} {good : U.Sound} {A : NativeAnchorState U v O E} {W : List (Fin g)}
    (N : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    {limit L : Fin g→Nat} (cost : D.Costed w v limit) (base : U.Costed t v L) (dom : D.Recrop U)
    (supply : InkSupply P I Q ρ) (pos : 0<ρ) (α0 : 0≤α) (rate : (v:Rat)*S.p≤α)
    (T : AnchorTags v g) (bound : T.Bounded C) (k : Nat)
    (primary : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (direct : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48) (τ0 : 0<τ)
    (p0 : 0≤p) (rateP : (v:Rat)*p≤(B:Rat))
    (lp : nativeSignedCutoff 4 τ (pairCharge (5*K) B (ρ⁻¹*α))≤v)
    (ld : nativeSignedCutoff 4 τ (BulkPulse.levy 24 48 (2*(ρ⁻¹*α*C^3)))≤v)

local notation "pairs" =>
  (S.pathEdgeMenu Q P I st σ N bal cost dom supply pos α0 rate primary τ0 p0 rateP lp)
local notation "pred" =>
  (S.pathPredMenu Q P I st σ N bal cost base dom supply pos α0 rate T bound k direct τ0 ld)


variable {L₀ : Fin g→Nat} {err C₀ price : Rat} {exp : Nat}
    (err0 : 0<err) (ready : U.Ready L₀ w v exp price C₀) (big : bulkAlarmCutoff K exp err C₀≤v)
    (mark : Fin D.jobs.length→Nat→Bool) (seed : BulkSeed R v c)

local notation "masked" => (seed.pathMaskedNew mark N bal ready err0 big)

/-- Fixed physical pairs, direct predecessor turns, and ordinary edges
excluding the marked children, all in the same fresh experiment. -/
noncomputable def pathFreshObservedWithPairs : List N.Alarm := (pairs++pred)++masked

local notation "All" => (S.pathFreshObservedWithPairs Q P I st σ N bal cost base dom supply pos α0 rate T bound k
  primary direct τ0 p0 rateP lp ld err0 ready big mark seed)

theorem path_fresh_pairs_tight_room (v2 : 2≤v) (exp4 : 4≤exp) : ((All).map Alarm.cost).sum≤1/4 := by
  have p := S.path_edge_menu_fee Q P I st σ N bal cost dom supply pos α0 rate primary τ0 p0 rateP lp
  have q := S.path_pred_menu_fee Q P I st σ N bal cost base dom supply pos α0 rate T bound k direct τ0 ld v2
  have e := seed.path_masked_new_cost mark N bal ready err0 big v2 exp4
  simp only [pathFreshObservedWithPairs,List.map_append,List.sum_append]
  exact Rat.le_trans (rat_add_le (rat_add_le (Rat.le_of_lt p) (Rat.le_of_lt q)) e) (by decide +kernel)

theorem path_fresh_pairs_room (v2 : 2≤v) (exp4 : 4≤exp) : ((All).map Alarm.cost).sum≤1/2 :=
  Rat.le_trans (S.path_fresh_pairs_tight_room Q P I st σ N bal cost base dom supply pos α0 rate
    T bound k primary direct τ0 p0 rateP lp ld err0 ready big mark seed v2 exp4) (by decide +kernel)

theorem path_fresh_masked_paid {Y : NativeAnchorState U v O E} {tr : Trace v}
    (hit : N.Reaches Y tr) (ok : ∀ a∈All,a.fail Y tr=false) (i : Fin g) (y z : Fin v) :
    BulkSeed.NewScore ((seed.pathOrdinaryPair mark i y z).onOriginal U) N Y tr U err C₀ :=
  seed.path_masked_new_paid mark N bal ready err0 big hit (fun a m=>ok a (List.mem_append_right _ m)) i y z

theorem path_fresh_originals_paid {Y : NativeAnchorState U v O E} {tr : Trace v}
    (ok : ∀ a∈All,a.fail Y tr=false) :
    (∀ a∈pairs,a.fail Y tr=false) ∧ (∀ a∈pred,a.fail Y tr=false) :=
  ⟨fun a h=>ok a (List.mem_append_left _ (List.mem_append_left _ h)),
   fun a h=>ok a (List.mem_append_left _ (List.mem_append_right _ h))⟩

end BHPT.AtomPrep.PinMerge.SeatPlan
