module
public import BHPT.PathCaseASlotUpper
public import BHPT.PathCaseAOrigBank

@[expose] public section

/-! The unweighted ordinary row census is enrolled before any anchor
is drawn, alongside the earlier degree tests. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary Decomp AtomDecomposition FamilyAnchorState NativeAnchorRun
variable {v g c K w : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}

namespace BulkSeed

noncomputable def withPathSlots (pre : Tests R v) (mark : Fin D.jobs.length→Nat→Bool) : Tests R v :=
  fun y => (fun a x=>if mark a x.val then 0 else 1)::pre y

theorem with_path_slots_length (pre : Tests R v) (mark : Fin D.jobs.length→Nat→Bool) (y : Fin v) :
    (withPathSlots pre mark y).length=(pre y).length+1 := rfl

theorem with_path_slots_keep (pre : Tests R v) (mark : Fin D.jobs.length→Nat→Bool) (y : Fin v) :
    pre y⊆withPathSlots pre mark y :=
  fun _ m=>List.mem_cons_of_mem _ m

end BulkSeed

namespace BulkBoard
variable (B : BulkBoard R v c) (M : B.Changes)
    {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : U.Sound}
    {A Z : NativeAnchorState U v O E} {W : List (Fin g)} {tr : Trace v}
    {limit L : Fin g→Nat} {exp : Nat} {price C err : Rat}

theorem path_slot_enrolled_native (pre : BulkSeed.Tests R v)
    (mark : Fin D.jobs.length→Nat→Bool) (same : ∀ a x,B.tagged M a x=mark a x.val)
    (y : Fin v) :
    B.ordinaryCoefficient M∈BulkSeed.withPathSlots pre mark y := by
  have e : B.ordinaryCoefficient M=(fun a (x : BulkSeed.Site (R:=R) y a)=>if mark a x.val then 0 else 1) := by
    funext a x
    unfold ordinaryCoefficient
    rw [←same a x]
    rfl
  rw [e]
  exact List.mem_cons_self

theorem path_slot_banked_from_original (dom : D.Recrop U) (early : B.Earlier)
    (run : NativeAnchorRun good p A W) (zero : ∀ i,(A.cur.A i).1=0) (names : B.label=Z.cur.label)
    (ready : U.Ready L w v exp price C) (cost : D.Costed w v limit)
    (X : U.Scaffold v) {Y : List (Fin v)} {r : Nat}
    (J : ActualHubAllocation X.hub (X.actualPinPool Y r))
    (keep : X.extendsOld J B.label) (bound : B.floor⁻¹*B.amp≤C)
    (V : BulkSeed.Tests R v) (mark : Fin D.jobs.length→Nat→Bool)
    (same : ∀ a x,B.tagged M a x=mark a x.val)
    (review : ∀ i y,∀ q∈BulkSeed.withPathSlots V mark y,
      BulkSeed.NewScore ((B.seed.atSlot i y q).onOriginal U) run Z tr U err C)
    (i : Fin g) (y : Fin v)
    (s t n : Rat)
    (sk : let T := B.census i y (B.ordinaryCoefficient M) (B.ordinary_coefficient_good M)
       Box (X.skelScore (T.scaledRow v)) s)
    (pin : let T := B.census i y (B.ordinaryCoefficient M) (B.ordinary_coefficient_good M)
       Box (X.paidScore J (T.scaledRow v)) t)
    (drift : let T := B.census i y (B.ordinaryCoefficient M) (B.ordinary_coefficient_good M)
       Box ((T.pulse.onOriginal U).compensator run tr/(v:Rat)) n)
    (fee0 : 0≤s+t+(err+n)) :
    (B.census i y (B.ordinaryCoefficient M) (B.ordinary_coefficient_good M)).Banked (s+t+(err+n)) := by
  let T := B.census i y (B.ordinaryCoefficient M) (B.ordinary_coefficient_good M)
  have peak : T.peak≤C := by
    change B.floor⁻¹*B.amp^1≤C
    rwa [Rat.pow_one]
  have alarm := review i y (B.ordinaryCoefficient M) (B.path_slot_enrolled_native M V mark same y)
  rw [←B.slot_static i y (B.ordinaryCoefficient M) (B.ordinary_coefficient_good M)] at alarm
  exact T.bank_on_original dom early (zero i) names run ready cost X J peak keep sk pin alarm drift fee0

end BulkBoard
end BHPT.AtomPrep.PinMerge
