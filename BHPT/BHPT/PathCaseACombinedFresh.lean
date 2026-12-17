module
public import BHPT.PathCaseACombinedMenus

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

/-- Two independently metered tests, both registered before choosing the
very same original anchor chronology. -/
noncomputable def pathFreshObserved : List N.Alarm := pairs++pred

local notation "Actual" => (S.pathFreshObserved Q P I st σ N bal cost base dom supply pos α0 rate T bound k
  primary direct τ0 p0 rateP lp ld)

theorem path_fresh_observed_room (v2 : 2≤v) : ((Actual).map Alarm.cost).sum≤1/2 :=
  Scaffold.path_combined_fresh_room pairs pred Alarm.cost 
    (S.path_edge_menu_fee Q P I st σ N bal cost dom supply pos α0 rate primary τ0 p0 rateP lp)
    (S.path_pred_menu_fee Q P I st σ N bal cost base dom supply pos α0 rate T bound k direct τ0 ld v2)

theorem path_fresh_observed_paid {Y : NativeAnchorState U v O E} {tr : Trace v}
    (ok : ∀ a∈Actual,a.fail Y tr=false) :
    (∀ a∈pairs,a.fail Y tr=false) ∧ (∀ a∈pred,a.fail Y tr=false) :=
  ⟨fun a h=>ok a (List.mem_append_left _ h),fun a h=>ok a (List.mem_append_right _ h)⟩

end BHPT.AtomPrep.PinMerge.SeatPlan
