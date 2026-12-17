module
public import BHPT.AtomBulkFinishBanked
public import BHPT.PathCaseADegreeRoleSplit

@[expose] public section

/-! The completed P crop has the same chronological anchors but is
not itself a tree-with-leaf-deletions. Transplant the published
observable, not the native run. The registered caps remain those of
the original physical source tariff. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition
open FamilyAnchorState FamilyAnchorState.NativeAnchorRun

variable {v g c K w : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}

namespace BulkPulse
variable {i : Fin g} (P : BulkPulse D i v)

def onOriginal (U : AtomDecomposition F K) : BulkPulse U i v :=
  ⟨P.raw,P.veto⟩

theorem on_original_read (S : D.Recrop U) (lab : Fin (F i).order→Fin v) (a : Fin (F i).order) (y : Fin v) :
    (P.onOriginal U).read lab a y=P.read lab a y := by
  unfold read onOriginal
  rw [S.direct i]

theorem on_original_price {w : Fin (F i).order→Nat} {C : Rat} :
    (P.onOriginal U).Priced w C ↔ P.Priced w C := Iff.rfl

end BulkPulse

namespace BulkCard

def onOriginal (k : BulkCard D v) (U : AtomDecomposition F K) : BulkCard U v :=
  ⟨k.guest,k.pulse.onOriginal U⟩

end BulkCard

theorem path_recrop_refl (U : AtomDecomposition F K) : U.Recrop U where
  anchors _ := rfl
  direct _ := rfl
  bridge _ := rfl
  refine _ A m := ⟨A,m,fun _ h=>h,fun _ h=>h⟩

namespace BulkSeed
variable (S : BulkSeed R v c) (V : Tests R v)

noncomputable def originalCards (U : AtomDecomposition F K) : List (BulkCard U v) :=
  (S.anchors V).map (fun k=>k.onOriginal U)

theorem original_slot_member (i : Fin g) (y : Fin v) {q} (mem : q∈V y) :
    (⟨i,(S.atSlot i y q).onOriginal U⟩ : BulkCard U v)∈S.originalCards V U :=
  List.mem_map.mpr ⟨_,S.registered_slot V i y mem,rfl⟩

noncomputable def withPathDegree
    (mark : Fin D.jobs.length→Nat→Bool) : Tests R v :=
  fun y => (fun a x=>if mark a x.val then 0 else
    (localDegree (BulkSeed.emptyRow (R:=R) y a) x:Rat)) :: V y

theorem with_path_degree_length (mark : Fin D.jobs.length→Nat→Bool) (y : Fin v) :
    (withPathDegree V mark y).length=(V y).length+1 := rfl

variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : U.Sound}
    {A Z : NativeAnchorState U v O E} {W : List (Fin g)} {tr : Trace v}
    {C err : Rat} {L : Fin g→Nat} {exp : Nat} {price : Rat} {ζ : Rat}

theorem select_original_census (M : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (ready : U.Ready L w v (exp+5) price C)
    (wide : ∀ y,(V y).length≤v^exp) (e0 : 0<err)
    (large : bulkAlarmCutoff K (exp+5) err C≤v) (other : List M.Alarm)
    (room : (other.map NativeAnchorRun.Alarm.cost).sum<7/8) :
    ∃ Z tr,M.Reaches Z tr ∧
      (∀ i y,∀ q∈V y,BulkSeed.NewScore ((S.atSlot i y q).onOriginal U) M Z tr U err C) ∧
      (∀ i y z,BulkSeed.NewScore ((S.atEdge i y z).onOriginal U) M Z tr U err C) ∧
      (∀ a∈other,a.fail Z tr=false) := by
  let cards := S.originalCards V U
  let bank := cards.flatMap (BulkCard.alarms M bal (path_recrop_refl U) ready e0 large)
  have few : cards.length≤v^(exp+5) := by
    have n2 : 2≤v := Nat.le_trans (by decide : 2≤2^16)
      ((Nat.le_log2 (Nat.ne_of_gt ready.pos)).mp ready.log_min)
    simpa only [cards,originalCards,List.length_map,S.same_length V] using
      S.polynomial V n2 ready.few (Nat.le_refl _) wide
  have charge : (bank.map NativeAnchorRun.Alarm.cost).sum≤1/8 :=
    BulkCard.account M bal (path_recrop_refl U) ready e0 large _ few
  have afford : ((bank++other).map NativeAnchorRun.Alarm.cost).sum<1 := by
    rw [List.map_append,List.sum_append];grind
  obtain ⟨Z,tr,hit,ok⟩ := M.choose_joint_alarms _ afford
  have clear : ∀ a∈bank,a.fail Z tr=false := fun a m => ok a (List.mem_append_left _ m)
  refine ⟨Z,tr,hit,?_,?_,fun a m => ok a (List.mem_append_right _ m)⟩
  · intro i y q h
    exact BulkCard.read_one M bal (path_recrop_refl U) ready e0 large cards hit clear _
      (S.original_slot_member V i y h)
  · intro i y z
    exact BulkCard.read_one M bal (path_recrop_refl U) ready e0 large cards hit clear _
      (List.mem_map.mpr ⟨_,S.registered_edge V i y z,rfl⟩)

end BulkSeed
end BHPT.AtomPrep.PinMerge
