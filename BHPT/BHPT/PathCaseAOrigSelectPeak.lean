module
public import BHPT.PathCaseAOrigActiveFloor
public import BHPT.PathCaseADegreeBankJoin

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkSeed
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition FamilyAnchorState FamilyAnchorState.NativeAnchorRun

variable {v g K w t c c₀ r : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p C Γ τ err price : Rat} {good : U.Sound} {A : NativeAnchorState U v O E} {W : List (Fin g)}
    {L M L' : Fin g→Nat} {exp : Nat}

/-- The source lower alarms, slot census (including the signed degree),
edge census, and all other native tests are paid on one original tape. -/
theorem select_source_and_census_with_peak (S : BulkSeed R v c) (V : Tests R v)
    (mark : Fin D.jobs.length→Nat→Bool)
    (N : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (ready : U.Ready L w v (exp+5) price Γ)
    (wide : ∀ y,(V y).length+1≤v^exp) (e0 : 0<err) (large : bulkAlarmCutoff K (exp+5) err Γ≤v)
    (cost : D.Costed w v M) (base : U.Costed t v L') (dom : D.Recrop U)
    (primary : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (direct : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48)
    (home : List (HubPlacement v g)) (T : AnchorTags v g) (bound : T.Bounded C)
    (p0 : 0≤p) (rate : (v:Rat)*p≤(c₀:Rat)) (τ0 : 0<τ)
    (lh : nativeSignedCutoff 4 τ (pairCharge (5*K) c₀ 1)≤v)
    (ld : nativeSignedCutoff 4 τ (BulkPulse.levy 24 48 (1*C^3))≤v)
    (other : List N.Alarm) (room : (other.map NativeAnchorRun.Alarm.cost).sum<3/4)
    (v2 : 2≤v) :
    let source := N.originalLowerMenu R cost base dom primary direct r home T bound bal p0 rate τ0 lh ld
    ∃ Z tr,N.Reaches Z tr ∧
      (∀ i y,∀ q∈withPathDegree V mark y,BulkSeed.NewScore ((S.atSlot i y q).onOriginal U) N Z tr U err Γ) ∧
      (∀ i y z,BulkSeed.NewScore ((S.atEdge i y z).onOriginal U) N Z tr U err Γ) ∧
      (∀ a∈source,a.fail Z tr=false) ∧ (∀ a∈other,a.fail Z tr=false) := by
  let source := N.originalLowerMenu R cost base dom primary direct r home T bound bal p0 rate τ0 lh ld
  have weight := N.originalLower_cost R cost base dom primary direct r home T bound bal p0 rate τ0 lh ld v2
  have afford : ((source++other).map NativeAnchorRun.Alarm.cost).sum<7/8 := by
    rw [List.map_append,List.sum_append]
    change (source.map NativeAnchorRun.Alarm.cost).sum<1/8 at weight
    grind only
  have count : ∀ y,(withPathDegree V mark y).length≤v^exp := by
    intro y
    rw [with_path_degree_length]
    exact wide y
  obtain ⟨Z,tr,hit,slot,edge,pass⟩ := S.select_original_census (withPathDegree V mark)
    N bal ready count e0 large (source++other) afford
  exact ⟨Z,tr,hit,slot,edge,fun a m=>pass a (List.mem_append_left _ m),
    fun a m=>pass a (List.mem_append_right _ m)⟩

end BHPT.AtomPrep.PinMerge.BulkSeed
