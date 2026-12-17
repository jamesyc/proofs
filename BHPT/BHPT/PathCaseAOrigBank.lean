module
public import BHPT.PathCaseARebaseCensus
public import BHPT.AtomBulkFinishBanked

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkReport
open Coins Nibble Binary Decomp AtomDecomposition
open FamilyAnchorState FamilyAnchorState.NativeAnchorRun

variable {v g c K w : Nat} {i : Fin g} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {B : BulkBoard R v c}
    {limit L : Fin g→Nat} {exp : Nat} {price C err fee : Rat}
    {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : U.Sound}
    {A Z : NativeAnchorState U v O E} {W : List (Fin g)} {tr : Trace v}
    (T : BulkReport B i)

theorem original_full_new (dom : D.Recrop U) (early : B.Earlier)
    (zero : (A.cur.A i).1=0) (names : B.label=Z.cur.label) :
    Scaffold.newScore U (T.scaledRow v) B.label=(T.pulse.onOriginal U).invoice A Z/(v:Rat) := by
  let g1 (j : Fin g) :=
    ((U j).newOrder.map fun a => T.scaledRow v j a (B.label j a)).sum
  have test : Scaffold.newScore U (T.scaledRow v) B.label=g1 i := by
    rw [Scaffold.newScore,chronNew,signed_gather,
      ←Lens.one_site _ (List.nodup_finRange g) (List.mem_finRange i) g1]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    by_cases e : j=i
    · rw [ite_eq_left e];rfl
    rw [ite_eq_right e]
    change ((U j).newOrder.map fun a => T.scaledRow v j a (B.label j a)).sum=0
    simp only [T.other_rate v e,rat_sum_const,Rat.mul_zero]
  rw [test,BulkPulse.invoice,zero,List.drop_zero,←names,Rat.div_def,Rat.mul_comm]
  simp only [g1,T.own_rate,T.at_prefix early,BulkPulse.on_original_read _ dom,rat_sum_map_scale]

theorem bank_on_original (dom : D.Recrop U) (early : B.Earlier) (zero : (A.cur.A i).1=0)
    (names : B.label=Z.cur.label) (M : NativeAnchorRun good p A W)
    (ready : U.Ready L w v exp price C) (cost : D.Costed w v limit)
    (A0 : U.Scaffold v) {Y : List (Fin v)} {r : Nat}
    (J : ActualHubAllocation A0.hub (A0.actualPinPool Y r))
    (bound : T.peak≤C) (keep : A0.extendsOld J B.label)
    {s t n : Rat} (sk : Box (A0.skelScore (T.scaledRow v)) s)
    (pin : Box (A0.paidScore J (T.scaledRow v)) t)
    (res : BulkSeed.NewScore (T.pulse.onOriginal U) M Z tr U err C)
    (drift : Box ((T.pulse.onOriginal U).compensator M tr/(v:Rat)) n)
    (fee0 : 0≤s+t+(err+n)) :
    T.Banked (s+t+(err+n)) := by
  have budget : (T.pulse.onOriginal U).Priced (U.fixedTest i []) C :=
    fun z u => (T.fixed_envelope cost dom z u).weaken (Rat.mul_le_mul_of_nonneg_left bound Rat.natCast_nonneg)
  apply T.of_scaled cost ready.pos fee0
  intro _
  apply T.assembled A0 J ready cost dom bound keep sk pin
  have rr := res budget
  rw [show ((T.pulse.onOriginal U).invoice A Z-(T.pulse.onOriginal U).compensator M tr)/(v:Rat)=
    (T.pulse.onOriginal U).invoice A Z/(v:Rat)-(T.pulse.onOriginal U).compensator M tr/(v:Rat) from by
      simp only [Rat.div_def,Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul]] at rr
  have k := rr.add drift
  rwa [Rat.sub_add_cancel,←T.original_full_new dom early zero names] at k

end BHPT.AtomPrep.PinMerge.BulkReport
