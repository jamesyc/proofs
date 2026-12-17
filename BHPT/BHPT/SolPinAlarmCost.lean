module
public import BHPT.SolSignedPinIRegister
public import BHPT.AtomDecompWcost

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Coins Nibble PinMerge PinColor PinSample PinSample.Meter Binary TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    {a : Rat} (a0 : 0<a) (a1 : a≤C.leaf)
    (M : Fin g×Fin v→Bool) (G : Graph v)
    {Z : List (Fin v)} {r : Nat}
    (W : FrozenHubCopies A.hub (A.actualPinPool Z r))

private theorem reindex_cost {α : Type} [DecidableEq α] {F G : List (Fibre α)}
    (eq : F=G) (a : Alarm F) : (eq ▸ a : Alarm G).cost=a.cost := by
  cases eq
  rfl

theorem weighted_pin_alarm_exact_cost (qd qs : TailScale) (stepD : qd.scale*4≤1/2) (stepS : qs.scale*4≤1/2)
    (burnD : 32*qd.scale*qd.scale*(A.hub.length:Rat)≤1/2) (burnS : 32*qs.scale*qs.scale*(v:Rat)≤1/2) :
    ((T.weightedPinAlarms a0 a1 M W G qd qs stepD stepS burnD burnS).map Alarm.cost).sum=
      ((v*v:Nat):Rat)*(qd.loss+qd.loss)+((g*v:Nat):Rat)*(qs.loss+qs.loss) := by
  unfold weightedPinAlarms
  rw [List.map_append,List.sum_append,bulk_sum_flat,bulk_sum_flat]
  congr 1
  · have row (y : Fin v) :
        (((List.finRange v).map (fun z=>T.directionPinAlarm a0 a1 M y z W qd stepD burnD)).map Alarm.cost).sum=
          (v:Rat)*(qd.loss+qd.loss) := by
      rw [List.map_map]
      change ((List.finRange v).map fun z=>(T.directionPinAlarm a0 a1 M y z W qd stepD burnD).cost).sum=_
      simp only [directionPinAlarm,FrozenHubCopies.fixedSignedAlarm,reindex_cost,OneHitRow.alarm]
      rw [rat_sum_const,List.length_finRange]
    rw [funext row,rat_sum_const,List.length_finRange,Rat.natCast_mul,Rat.mul_assoc]
  · have row (i : Fin g) :
        (((List.finRange v).map (fun z=>T.slotPinAlarm a0 a1 G i z W qs stepS burnS)).map Alarm.cost).sum=
          (v:Rat)*(qs.loss+qs.loss) := by
      rw [List.map_map]
      change ((List.finRange v).map fun z=>(T.slotPinAlarm a0 a1 G i z W qs stepS burnS).cost).sum=_
      simp only [slotPinAlarm,FrozenHubCopies.signedWatch]
      rw [rat_sum_const,List.length_finRange]
    rw [funext row,rat_sum_const,List.length_finRange,Rat.natCast_mul,Rat.mul_assoc]

theorem weighted_pin_alarm_small_menu (e : Nat) (big : 16≤v.log2) (few : v*v+g*v≤v^e)
    (error : Rat) (ep : 0<error)
    (step : (dyadicScale v e error ep).scale*4≤1/2)
    (burnD : 32*(dyadicScale v e error ep).scale*(dyadicScale v e error ep).scale*(A.hub.length:Rat)≤1/2)
    (burnS : 32*(dyadicScale v e error ep).scale*(dyadicScale v e error ep).scale*(v:Rat)≤1/2) :
    let q := dyadicScale v e error ep
    ((T.weightedPinAlarms a0 a1 M W G q q step step burnD burnS).map Alarm.cost).sum≤1/8 := by
  intro q
  rw [T.weighted_pin_alarm_exact_cost a0 a1 M G W]
  have p := poly_price big few ep
  simpa only [Rat.natCast_add,Rat.add_mul] using p

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
