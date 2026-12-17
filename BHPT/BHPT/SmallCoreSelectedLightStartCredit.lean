module
public import BHPT.SmallCoreExceptionalHeavyTrueEntry
public import BHPT.SmallCoreExceptionalLightRootBill

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.NamedSelectedPrefix
open Assisted DiffuseOwner ExceptionalSelected Regular.Layout.SpreadMarch HeavyDateRoster
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
    {n p : Nat} {β : Rat} {qual : Fin (m+1)→Bool}
    (Z : Layout G F D n Paper.R Paper.δ β p qual)
    (A : Z.NativeAuxTape) (P : Z.NamedSelectedPrefix A)
local notation "N" => (m+1+p)
local notation "K" => A.U.length
local notation "W" => Z.restLabels
local notation "T" => (fun i : Fin K =>Z.exceptionalFamily (A.U.get i))
local notation "V" => (P.family Z A)
local notation "C" => (SelectedInputFamily.cells Z A)

private theorem heavy_child_meter_mono
    {kind : ∀ i : Fin K,Fin ((T i).order)→Fin 3} {floor : Nat} {ids : List (Fin K)}
    {S U : Z.HeavyWorld K}
    (run : TracedRun Z ((V).roster Z A kind) C A.U W floor ids S U) (x : Fin N) :
    forestLoad S.meter.selectedChildren x≤forestLoad U.meter.selectedChildren x := by
  induction run with
  | done => exact Nat.le_refl _
  | @add i I S U ban row rest ih =>
    let live := row.paid
    let next := live.nextMeter Z S.meter
    have eq : ∃ bill,next.selectedChildren=bill++S.meter.selectedChildren :=
      ⟨_,rfl⟩
    obtain ⟨bill,quotes⟩ := eq
    apply Nat.le_trans _ ih
    change _≤forestLoad next.selectedChildren x
    rw [quotes,show forestLoad (_++_) x=_ from mass_append_exact _ _ _]
    exact Nat.le_add_left _ _

theorem initial_light_credits
    (kind : ∀ i : Fin K,Fin ((T i).order)→Fin 3)
    {M : DonorMeters N} (owned : M.selectedChildren.Perm (P.ledger.flatMap (fun r=>r.2.selectedChildren)))
    {floor : Nat} {last : Z.HeavyWorld K}
    (run : TracedRun Z ((V).roster Z A kind) C A.U W floor ((V).heavyIds Z A)
      ((V).firstWorld Z A P.trace M) last) :
    ∀ y∈W,forestLoad (Z.lightOriginalCredits ((V).roster Z A kind) C W ((V).lightIds Z A)) y≤
      forestLoad last.meter.selectedChildren y := by
  intro x _
  apply Nat.le_trans _ (P.heavy_child_meter_mono Z A run x)
  change forestLoad (P.initialRootedQuote Z A kind ((V).lightIds Z A)) x≤forestLoad M.selectedChildren x
  rw [DonorMeters.forestLoad_perm (owned.trans (P.initial_selected_exact Z A kind).symm)]
  unfold initialRootedQuote TracedRun.originalRootedPrefix forestLoad
  rw [mass_flat,mass_flat]
  exact Nat.le_trans (Nat.le_of_eq (DegreeLedger.sum_filter_as_weight _ _ _))
    (DegreeLedger.sum_map_le _ _ _ (fun u _=>by split <;> omega))

end BHPT.SmallCore.Regular.Layout.NamedSelectedPrefix
