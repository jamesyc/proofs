module
public import BHPT.AtomBulkFinishCards

@[expose] public section

/-! # Substituting the realized adaptive bill into the signed ledger

The guest source is the uncropped original for the price and the
sorted, possibly cropped guest for the observations. Both have
identical schedules, including the order of all new anchors.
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

namespace BulkReport
variable (T : BulkReport B i)

theorem full_new (early : B.Earlier) (zero : (A.cur.A i).1=0)
    (order : (D i).newOrder=(U i).newOrder) (names : B.label=Z.cur.label) :
    Scaffold.newScore U (T.scaledRow v) B.label=T.pulse.invoice A Z/(v:Rat) := by
  let g1 (j : Fin g) :=
    ((U j).newOrder.map fun a => T.scaledRow v j a (B.label j a)).sum
  have test : Scaffold.newScore U (T.scaledRow v) B.label=g1 i := by
    rw [Scaffold.newScore,chronNew,signed_gather,
      ←Lens.one_site _ (List.nodup_finRange g) (List.mem_finRange i) g1]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    by_cases e : j=i
    · rw [ite_eq_left e]; rfl
    rw [ite_eq_right e]
    change ((U j).newOrder.map fun a => T.scaledRow v j a (B.label j a)).sum=0
    simp only [T.other_rate v e,rat_sum_const,Rat.mul_zero]
  rw [test,BulkPulse.invoice,zero,List.drop_zero,order,←names,Rat.div_def,Rat.mul_comm]
  simp only [g1,T.own_rate,T.at_prefix early,rat_sum_map_scale]

noncomputable def update (U : AtomDecomposition F K) (M : NativeAnchorRun good p A W)
    (t : Trace v) : Rat :=
  Scaffold.newScore U (T.scaledRow v) B.label-T.pulse.compensator M t/(v:Rat)

theorem apply_native (early : B.Earlier) (zero : (A.cur.A i).1=0)
    (order : (D i).newOrder=(U i).newOrder) (names : B.label=Z.cur.label)
    (cost : D.Costed w v limit) (dom : D.Recrop U)
    (M : NativeAnchorRun good p A W)
    (proof : BulkSeed.NewScore T.pulse M Z tr U err C)
    (cap : T.peak≤C) : Box (T.update U M tr) err := by
  have bound : T.pulse.Priced (U.fixedTest i []) C :=
    fun z u => ((T.fixed_envelope cost dom) z u).weaken (Rat.mul_le_mul_of_nonneg_left cap Rat.natCast_nonneg)
  have ok := proof bound
  rw [update,T.full_new early zero order names]
  rw [show T.pulse.invoice A Z/(v:Rat)-T.pulse.compensator M tr/(v:Rat)=
        (T.pulse.invoice A Z-T.pulse.compensator M tr)/(v:Rat) by simp only [Rat.div_def];grind]
  exact ok

theorem signed_assembly (A0 : U.Scaffold v) {Y : List (Fin v)} {r : Nat}
    (J : ActualHubAllocation A0.hub (A0.actualPinPool Y r))
    (M : NativeAnchorRun good p A W)
    (ready : U.Ready L w v exp price C) (cost : D.Costed w v limit)
    (dom : D.Recrop U) (bound : T.peak≤C) (keep : A0.extendsOld J B.label)
    {s t n : Rat} (sk : Box (A0.skelScore (T.scaledRow v)) s)
    (pin : Box (A0.paidScore J (T.scaledRow v)) t)
    (res : Box (T.update U M tr) err)
    (drift : Box (T.pulse.compensator M tr/(v:Rat)) n) :
    Box ((v:Rat)⁻¹*T.delivered) (s+t+(err+n)) := by
  apply T.assembled A0 J ready cost dom bound keep sk pin
  have q := res.add drift
  rwa [update,Rat.sub_add_cancel] at q

end BulkReport

namespace BulkBoard
variable (B : BulkBoard R v c) (M : NativeAnchorRun good p A W)
    {V : BulkSeed.Tests R v}
    (paid : B.seed.Reviewed V M Z tr U err C)
    (early : B.Earlier) (zero : ∀ i,(A.cur.A i).1=0)
    (order : ∀ i,(D i).newOrder=(U i).newOrder) (names : B.label=Z.cur.label)
    (cost : D.Costed w v limit) (dom : D.Recrop U)

include paid early zero order names cost dom in
theorem slot_update (i : Fin g) (y : Fin v) {q : B.Field Rat} (ok : B.coefficients q)
    (m : q∈V y) (peak : B.floor⁻¹*B.amp≤C) :
    Box ((B.census i y q ok).update U M tr) err := by
  have high : (B.census i y q ok).peak≤C := by
    change B.floor⁻¹*B.amp^1≤C
    rwa [Rat.pow_one]
  have r := paid.slots i y q m
  rw [←B.slot_static i y q ok] at r
  exact (B.census i y q ok).apply_native early (zero i) (order i) names cost dom M r high

include paid early zero order names cost dom in
theorem edge_update (i : Fin g) (y z : Fin v) (peak : B.floor⁻¹*B.amp^2≤C) :
    Box ((B.inner i y z).update U M tr) err := by
  have r := paid.edges i y z
  rw [←B.edge_static i y z] at r
  exact (B.inner i y z).apply_native early (zero i) (order i) names cost dom M r peak

end BulkBoard
end BHPT.AtomPrep.PinMerge
