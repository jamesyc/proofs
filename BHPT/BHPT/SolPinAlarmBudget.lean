module
public import BHPT.SolPinAlarmCost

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

theorem weighted_pin_alarm_sixteenth (e : Nat) (big : 16≤v.log2) (few : 2*(v*v+g*v)≤v^e)
    (error : Rat) (ep : 0<error)
    (step : (dyadicScale v e error ep).scale*4≤1/2)
    (burnD : 32*(dyadicScale v e error ep).scale*(dyadicScale v e error ep).scale*(A.hub.length:Rat)≤1/2)
    (burnS : 32*(dyadicScale v e error ep).scale*(dyadicScale v e error ep).scale*(v:Rat)≤1/2) :
    let q := dyadicScale v e error ep
    ((T.weightedPinAlarms a0 a1 M W G q q step step burnD burnS).map Alarm.cost).sum≤1/16 := by
  intro q
  rw [T.weighted_pin_alarm_exact_cost a0 a1 M G W]
  have want := poly_price big few ep
  change ((2*(v*v+g*v):Nat):Rat)*(q.loss+q.loss)≤1/8 at want
  rw [Rat.natCast_mul,Rat.natCast_add] at want
  change 2*(((v*v:Nat):Rat)+((g*v:Nat):Rat))*(q.loss+q.loss)≤1/8 at want
  grind

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
