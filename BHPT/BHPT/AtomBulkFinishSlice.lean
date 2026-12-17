module
public import BHPT.AtomBulkFinishTake

@[expose] public section

/-! # Precommit all one-orientation restricted edge cards

Combine with the pre-existing card family to monitor all unmarked
edges, as well as all signed one-site charges (including marked
children counted at their parents).  Both receipts concern a single
actual reveal, at a combined deterministic price of at most 1/4.
-/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

open FamilyAnchorState FamilyAnchorState.NativeAnchorRun
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : D.Sound}
variable {A Z : NativeAnchorState D v O E} {W : List (Fin g)} {tr : Trace v}

open AtomDecomposition
variable {C err : Rat} {L : Fin g→Nat} {exp : Nat} {price : Rat}

variable {B : BulkBoard R v c}

namespace BulkSeed
variable (S : BulkSeed R v c) (J : Cut R v)

noncomputable def sliced : List (BulkCard D v) :=
  (List.finRange g).flatMap fun i => (List.finRange v).flatMap fun y =>
    (List.finRange v).map fun z => ⟨i,S.atCut J i y z⟩

theorem sliced_size : (S.sliced J).length=g*(v*v) := by
  simp only [sliced,List.length_flatMap,List.length_map,List.length_finRange,
    DegreeLedger.sum_map_const]
  exact Nat.mul_comm _ _

theorem sliced_mem (i : Fin g) (y z : Fin v) :
    (⟨i,S.atCut J i y z⟩ : BulkCard D v)∈S.sliced J :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_flatMap.mpr
    ⟨y,List.mem_finRange y,List.mem_map.mpr ⟨z,List.mem_finRange z,rfl⟩⟩⟩

def CutReview (M : NativeAnchorRun good p A W) (Z : NativeAnchorState D v O E)
    (tr : Trace v) (U : AtomDecomposition F K) (err C : Rat) : Prop :=
  ∀ i y z,NewScore (S.atCut J i y z) M Z tr U err C

theorem select_with_cut (V : Tests R v) (M : NativeAnchorRun good p A W)
    (bal : A.cur.todoBalance W) (dom : D.Recrop U)
    (ready : U.Ready L w v (exp+5) price C)
    (wide : ∀ y,(V y).length≤v^exp) (e0 : 0<err)
    (large : bulkAlarmCutoff K (exp+5) err C≤v) (other : List M.Alarm)
    (room : (other.map NativeAnchorRun.Alarm.cost).sum<3/4) :
    ∃ Z tr,M.Reaches Z tr ∧ S.Reviewed V M Z tr U err C ∧ S.CutReview J M Z tr U err C ∧
      (∀ a∈other,a.fail Z tr=false) := by
  have n2 : 2≤v := Nat.le_trans (by decide : 2≤2^16)
    ((Nat.le_log2 (Nat.ne_of_gt ready.pos)).mp ready.log_min)
  have few : (S.sliced J).length≤v^(exp+5) := by
    rw [S.sliced_size J]
    have gg : g≤v^2 := Nat.le_trans ready.few (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right v n2)
    have u := Nat.mul_le_mul_right (v*v) gg
    rw [←Nat.pow_two,←Nat.pow_add] at u
    rw [←Nat.pow_two]
    exact Nat.le_trans u (Nat.pow_le_pow_right ready.pos (show 2+2≤exp+5 by omega))
  let bank := (S.sliced J).flatMap (BulkCard.alarms M bal dom ready e0 large)
  have charge : (bank.map NativeAnchorRun.Alarm.cost).sum≤1/8 :=
    BulkCard.account M bal dom ready e0 large _ few
  have afford : ((bank++other).map NativeAnchorRun.Alarm.cost).sum<7/8 := by
    rw [List.map_append,List.sum_append]
    grind
  obtain ⟨Z,tr,hit,paid,ok⟩ := S.native_selection V M bal dom ready wide e0 large _ afford
  have clear : ∀ a∈bank,a.fail Z tr=false := fun a m => ok a (List.mem_append_left _ m)
  exact ⟨Z,tr,hit,paid,fun i y z => BulkCard.read_one M bal dom ready e0 large _ hit clear _
    (S.sliced_mem J i y z),fun a m => ok a (List.mem_append_right _ m)⟩

end BulkSeed

namespace BulkBoard

theorem cut_update (B : BulkBoard R v c) (M : NativeAnchorRun good p A W)
    {J : BulkSeed.Cut R v} (paid : B.seed.CutReview J M Z tr U err C)
    (early : B.Earlier) (zero : ∀ i,(A.cur.A i).1=0)
    (order : ∀ i,(D i).newOrder=(U i).newOrder) (names : B.label=Z.cur.label)
    (cost : D.Costed w v limit) (dom : D.Recrop U)
    (i : Fin g) (y z : Fin v) (peak : B.floor⁻¹*B.amp^2≤C) :
    Box (((B.inner i y z).take (J z)).update U M tr) err := by
  have r := paid i y z
  rw [←B.edge_take_static J i y z] at r
  exact ((B.inner i y z).take (J z)).apply_native early (zero i) (order i) names cost dom M r peak

end BulkBoard
end BHPT.AtomPrep.PinMerge
