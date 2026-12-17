module
public import BHPT.PhysicalActiveFloor
public import BHPT.PhysicalWideRelease
public import BHPT.PhysicalChargeStrict
public import BHPT.PhysicalPressureSettlement

@[expose] public section

/-! Prior to any successful branch the pressure sampler can pay for
all negative primary readings, strict charge and linear-width masks.
The complete extra menu is strictly cheaper than 13/64. -/
namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion SmallMenu

variable {v g K w l n m e c₀ : Nat} {F : Family g}
    (S : Stage F K w l v) (crop : S.Crops) (X : S.uncut.Scaffold v)
    (R : (S.result crop).Expansion)
    {L L' : Fin g→Nat} {exp : Nat} {z C₀ : Rat}
    (cost : (S.result crop).Costed w v L) (ready : S.uncut.Ready L' w v exp z C₀)
    (dom : (S.result crop).Recrop S.uncut)
    (l0 : 0<l) (sc : AnchorScale w K v) (cheap : w≤(max 2 v.log2)^2)
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {A : NativeAnchorState (S.result crop) v O E} {W : List (Fin g)}
    {p C τ : Rat} (terms : DegreeTerms (S.result crop) v c₀ p)
    (r : Nat) (T : AnchorTags v g) (bound : T.Bounded C)
    (N : NativeAnchorRun (S.sound crop) p A W) (bal : A.cur.todoBalance W)
    (mask : 4*2^e*m*c₀≤v) (τ0 : 0<τ)
    (lh : nativeSignedCutoff 4 τ (pairCharge (5*K) c₀ 1)≤v)
    (ld : nativeSignedCutoff 4 τ (BulkPulse.levy 24 48 (1*C^3))≤v)

local notation "price" => S.paired_price l0 ready.few ready.pos sc ready.fits
local notation "fit" => group_price ready.original ready.fits ready.nohub ready.few ready.pos terms.large
    [Hop.direct] (by decide)
local notation "guard₁" => N.taxMenu bal terms (taxWeight (S.result crop) w)
     (S.tax_width crop terms.large sc cheap) (S.tax_inventory crop ready.few ready.positive l0)
local notation "guard₂" => N.screenAlarms bal dom ready.original X.valid.no_hub ready.fits
    ready.few ready.pos terms.lawful terms.rate mask
local notation "guard₃" => N.lowerMenu R cost ready.original dom price fit r X.hub T
    bound bal terms.lawful terms.rate τ0 lh ld

noncomputable def negativeMenu : List N.Alarm :=
  guard₁++guard₂++guard₃

theorem negative_cost (h : Screen v m e) :
    ((S.negativeMenu crop X R cost ready dom l0 sc cheap terms r T bound N bal mask τ0 lh ld).map
      Alarm.cost).sum<13/64 := by
  have h₁ := S.tax_room crop ready.positive l0 ready.few sc cheap terms N bal
  have h₂ := N.screen_alarm_cost bal dom ready.original X.valid.no_hub ready.fits ready.few
    ready.pos terms.lawful terms.rate mask h
  have v2 : 2≤v := Nat.le_trans (Nat.le_mul_of_pos_right 2 terms.positive) terms.few
  have h₃ := N.lower_cost R cost ready.original dom price fit r X.hub T bound
    bal terms.lawful terms.rate τ0 lh ld v2
  rw [negativeMenu,List.map_append,List.map_append,List.sum_append,List.sum_append]
  grind only

theorem start_stocks {pair cap b radius : Nat} {home : List (HubPlacement v g)}
    (Rule : StepRule (S.result crop) v O E p)
    (ok : N.Consistent (fun Y=>Y.ShortReady home radius pair cap b) Rule) :
    A.cur.exactCharges := by
  cases N with
  | finish => exact ok.1.stocks
  | draw => exact ok.1.1.stocks

include X in
theorem retained_spine {Y : NativeAnchorState (S.result crop) v O E} {tr : Trace v}
    (hit : N.Reaches Y tr) {Z : List (Fin v)} {rr : Nat}
    (B : ActualHubAllocation X.hub (X.actualPinPool Z rr)) (keep : X.extendsOld B A.cur.label) :
    ∀ i,∀ x∈(S.result crop i).skeleton,Y.cur.label i x∈X.occupied i := by
  intro i x m
  have old : x∈(S.result crop i).old := List.mem_append_left _ m
  have eq := (BulkPulse.retained N hit (List.mem_append_left _ old)).trans
    ((keep i x old).trans (X.label_keeps_scaffold B m))
  rw [eq]
  exact List.mem_map_of_mem (f:=X.label i) m

end BHPT.AtomPrep.Decomp.Stage
