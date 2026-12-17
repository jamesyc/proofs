module
public import BHPT.AtomBulkFinishNativeAlarm
public import BHPT.AtomDecompACtests

@[expose] public section

/-! # Joint alarm cards on the actual anchor reveal

Each card has a static owner and can be submitted after the shared
color tape exists, but before new anchors are drawn. The original
RowPrice supplies both the one-step width and the cumulative variance.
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


structure BulkCard (D : AtomDecomposition F K) (v : Nat) where
  guest : Fin g
  pulse : BulkPulse D guest v

def bulkAlarmCutoff (K exp : Nat) (err C : Rat) :=
  nativeSignedCutoff exp err (BulkPulse.levy (5*K) 6 C)

namespace BulkCard
variable (M : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (dom : D.Recrop U) (ready : U.Ready L w v exp price C)
    (e0 : 0<err) (large : bulkAlarmCutoff K exp err C≤v)

theorem fixed (ready : U.Ready L w v exp price C) (i : Fin g) :
    U.RowPrice (atOne i (U.tariff [])) v v (5*K) 6 :=
  have priced := scale_at_cutoff w K v ready.positive (Nat.le_trans (Nat.le_max_left _ _) ready.big)
  guest_price ready.original ready.fits ready.nohub ready.pos ready.bounded priced.sparse i

noncomputable def alarms (k : BulkCard D v) : List M.Alarm :=
  let one := k.pulse.notice M bal dom (fixed ready k.guest) ready.nonneg e0 large
  [one false,one true]

theorem account (cards : List (BulkCard D v)) (n : cards.length≤v^exp) :
    let bank := cards.flatMap (alarms M bal dom ready e0 large)
    (bank.map NativeAnchorRun.Alarm.cost).sum≤1/8 := by
  have add : ((cards.flatMap (alarms M bal dom ready e0 large)).map
        NativeAnchorRun.Alarm.cost).sum=
      (cards.length:Rat)*(BulkPulse.fee v exp+BulkPulse.fee v exp) := by
    clear n
    induction cards with
    | nil => simp
    | cons k cards ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.length_cons,
        Rat.natCast_add,Rat.natCast_ofNat]
      change [BulkPulse.fee v exp,BulkPulse.fee v exp].sum+_ = _
      rw [List.sum_cons,List.sum_singleton]
      grind
  dsimp only
  rw [add]
  have debit := PinSample.Meter.poly_price ready.log_min n e0
  simp only [TailScale.loss,dyadic_cost] at debit
  exact debit

theorem read_one (cards : List (BulkCard D v)) (hit : M.Reaches Z tr)
    (clear : ∀ a∈cards.flatMap (alarms M bal dom ready e0 large),a.fail Z tr=false)
    (P : BulkPulse D i v) (mem : (⟨i,P⟩ : BulkCard D v)∈cards)
    (bounded : P.Priced (U.fixedTest i []) C) :
    Box ((P.invoice A Z-P.compensator M tr)/(v:Rat)) err := by
  have guard : P.Priced ((atOne i (U.tariff [])) i) C := by
    have eq : atOne i (U.tariff []) i=U.fixedTest i [] := by
      funext a
      exact ite_eq_left rfl
    rwa [eq]
  apply P.permitted M bal dom (fixed ready i) ready.nonneg e0 large hit guard
  intro down
  apply clear
  apply List.mem_flatMap.mpr
  refine ⟨_,mem,?_⟩
  cases down with
  | false => exact List.mem_cons_self
  | true => exact List.mem_cons_of_mem _ List.mem_cons_self

end BulkCard

namespace BulkSeed
variable (S : BulkSeed R v c) (V : Tests R v)

noncomputable def anchors : List (BulkCard D v) :=
  (List.finRange g).flatMap fun i => (List.finRange v).flatMap fun y =>
    (V y).map (fun q => ⟨i,S.atSlot i y q⟩) ++ (List.finRange v).map (fun z => ⟨i,S.atEdge i y z⟩)

theorem registered_slot (i : Fin g) (y : Fin v)
    {q} (m : q∈V y) : (⟨i,S.atSlot i y q⟩ : BulkCard D v)∈S.anchors V :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_flatMap.mpr
    ⟨y,List.mem_finRange y,List.mem_append_left _ (List.mem_map.mpr ⟨q,m,rfl⟩)⟩⟩

theorem registered_edge (i : Fin g) (y z : Fin v) :
    (⟨i,S.atEdge i y z⟩ : BulkCard D v)∈S.anchors V :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_flatMap.mpr
    ⟨y,List.mem_finRange y,List.mem_append_right _ (List.mem_map.mpr ⟨z,List.mem_finRange z,rfl⟩)⟩⟩

theorem same_length : (S.anchors V).length=(S.inventory V).length := by
  simp only [anchors,inventory,List.length_flatMap,List.length_append,List.length_map]

def NewScore (P : BulkPulse D i v) (M : NativeAnchorRun good p A W)
    (Z : NativeAnchorState D v O E) (tr : Trace v) (U : AtomDecomposition F K)
    (err C : Rat) : Prop :=
  P.Priced (U.fixedTest i []) C →
    Box ((P.invoice A Z-P.compensator M tr)/(v:Rat)) err

structure Reviewed (M : NativeAnchorRun good p A W) (Z : NativeAnchorState D v O E)
    (tr : Trace v) (U : AtomDecomposition F K) (err C : Rat) : Prop where
  slots : ∀ i y,∀ q∈V y,NewScore (S.atSlot i y q) M Z tr U err C
  edges : ∀ i y z,NewScore (S.atEdge i y z) M Z tr U err C

theorem native_selection (M : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (dom : D.Recrop U) (ready : U.Ready L w v (exp+5) price C)
    (wide : ∀ y,(V y).length≤v^exp) (e0 : 0<err)
    (large : bulkAlarmCutoff K (exp+5) err C≤v) (other : List M.Alarm)
    (room : (other.map NativeAnchorRun.Alarm.cost).sum<7/8) :
    ∃ Z tr,M.Reaches Z tr ∧ S.Reviewed V M Z tr U err C ∧
      (∀ a∈other,a.fail Z tr=false) := by
  have few : (S.anchors V).length≤v^(exp+5) := by
    rw [S.same_length V]
    have n2 : 2≤v := Nat.le_trans (by decide : 2≤2^16) ((Nat.le_log2 (Nat.ne_of_gt ready.pos)).mp ready.log_min)
    exact S.polynomial V n2 ready.few (Nat.le_refl _) wide
  let bank := (S.anchors V).flatMap (BulkCard.alarms M bal dom ready e0 large)
  have charge : (bank.map NativeAnchorRun.Alarm.cost).sum≤1/8 :=
    BulkCard.account M bal dom ready e0 large _ few
  have afford : ((bank++other).map NativeAnchorRun.Alarm.cost).sum<1 := by
    rw [List.map_append,List.sum_append]
    grind
  obtain ⟨Z,tr,hit,ok⟩ := M.choose_joint_alarms _ afford
  have clear : ∀ a∈bank,a.fail Z tr=false := fun a m => ok a (List.mem_append_left _ m)
  refine ⟨Z,tr,hit,⟨?_,?_⟩,fun a m => ok a (List.mem_append_right _ m)⟩
  · intro i y q h
    exact BulkCard.read_one M bal dom ready e0 large _ hit clear _ (S.registered_slot V i y h)
  · intro i y z
    exact BulkCard.read_one M bal dom ready e0 large _ hit clear _ (S.registered_edge V i y z)

end BulkSeed
end BHPT.AtomPrep.PinMerge
