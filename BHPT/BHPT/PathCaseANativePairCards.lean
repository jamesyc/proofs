module
public import BHPT.PathCaseAPairAlarm
public import BHPT.PathCaseACombinedFresh
public import BHPT.PathCaseACombinedOld

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkSeed
open Coins Nibble PinSample AtomDecomposition FamilyAnchorState.NativeAnchorRun FamilyAnchorState
variable {v g c K w r exp : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (S : BulkSeed R v c) (mark : Fin D.jobs.length→Nat→Bool)

noncomputable def pairPinCards : List (PinCard F v) :=
  (S.pairCards mark U).map (fun x=>⟨x.guest,x.pulse.raw⟩)

theorem pair_pin_card_mem (i : Fin g) (y z : Fin v) :
    (⟨i,(S.pathOrdinaryPair mark i y z).raw⟩ : PinCard F v)∈S.pairPinCards (U:=U) mark :=
  List.mem_map.mpr ⟨_,S.native_pair_card mark U i y z,rfl⟩

include S mark in
theorem path_pair_card_size (v2 : 2≤v) (few : g≤2*v) (exp4 : 4≤exp) :
    (S.pairCards mark U).length≤v^exp := by
  rw [S.native_pair_card_count mark U]
  exact Nat.le_trans
    (show g*v^2≤v^4 by
      calc
        g*v^2 ≤ (2*v)*v^2 := Nat.mul_le_mul_right _ few
        _ ≤ (v*v)*v^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right v v2)
        _ = v^4 := by rw [show 4=2+2 from rfl,Nat.pow_add,Nat.pow_two v])
    (Nat.pow_le_pow_right (by omega) exp4)

variable (X : U.Scaffold v) {Z : List (Fin v)} (B : FrozenHubCopies X.hub (X.actualPinPool Z r))
    {L : Fin g→Nat} {e C : Rat} (old : U.Ready L w v exp e C) (e0 : 0<e)

noncomputable def pairPinCardAlarm (card : PinCard F v) : Alarm B.stock :=
  B.signedWatch (X.commit (card.submit old)) (dyadicScale v exp e e0)
    (X.ready (card.submit old) e0)

noncomputable def pathMaskedPins : List (Alarm B.stock) :=
  (S.pairPinCards (U:=U) mark).map (pairPinCardAlarm X B old e0)

theorem path_masked_pin_cost (v2 : 2≤v) (exp4 : 4≤exp) :
    ((S.pathMaskedPins mark X B old e0).map PinSample.Alarm.cost).sum≤1/8 := by
  simp only [pathMaskedPins,List.map_map,Function.comp_def,pairPinCardAlarm,FrozenHubCopies.signedWatch,
    rat_sum_const,pairPinCards]
  exact Meter.poly_price old.log_min (S.path_pair_card_size (U:=U) mark v2 old.few exp4) e0

theorem path_masked_pin_paid {q : List (List B.Copy)} (paid : Joint B.stock q)
    (pass : ∀ a∈S.pathMaskedPins mark X B old e0,a.signal q=false)
    (i : Fin g) (y z : Fin v) :
    X.Reviewed B paid v e C ⟨i,(S.pathOrdinaryPair mark i y z).raw⟩ := by
  let card : PinCard F v := ⟨i,(S.pathOrdinaryPair mark i y z).raw⟩
  have tok := pass _ (List.mem_map_of_mem (f:=pairPinCardAlarm X B old e0)
    (S.pair_pin_card_mem (U:=U) mark i y z))
  change B.signedAlarm (X.commit (card.submit old)) (dyadicScale v exp e e0) q=false at tok
  have k := X.paid_error B (card.submit old).paid
    (ratio_nonneg (card.submit old).positive (card.submit old).row.unit_pos) paid tok
  intro bill agree
  rw [←X.paid_agrees B agree paid,←X.forecast_agrees B agree]
  exact ⟨Rat.le_of_lt k.1,Rat.le_of_lt k.2⟩

variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p z C : Rat} {good : U.Sound}
    {A Y : NativeAnchorState U v O E} {W : List (Fin g)} {tr : Trace v}
    (M : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (ready : U.Ready L w v exp z C) {e : Rat} (e0 : 0<e) (big : bulkAlarmCutoff K exp e C≤v)

noncomputable def pathMaskedNew : List M.Alarm :=
  (S.pairCards mark U).flatMap (BulkCard.alarms M bal (path_recrop_refl U) ready e0 big)

theorem path_masked_new_cost (v2 : 2≤v) (exp4 : 4≤exp) :
    ((S.pathMaskedNew mark M bal ready e0 big).map NativeAnchorRun.Alarm.cost).sum≤1/8 :=
  BulkCard.account M bal (path_recrop_refl U) ready e0 big _
    (S.path_pair_card_size (U:=U) mark v2 ready.few exp4)

theorem path_masked_new_paid
    (reach : M.Reaches Y tr) (pass : ∀ a∈S.pathMaskedNew mark M bal ready e0 big,a.fail Y tr=false)
    (i : Fin g) (y z : Fin v) :
    NewScore ((S.pathOrdinaryPair mark i y z).onOriginal U) M Y tr U e C := by
  intro priced
  exact BulkCard.read_one M bal (path_recrop_refl U) ready e0 big _ reach pass _
    (S.native_pair_card mark U i y z) priced

end BHPT.AtomPrep.PinMerge.BulkSeed
