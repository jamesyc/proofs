module
public import BHPT.SolPinFixedSignedAlarm
public import BHPT.SolSignedPinSlot

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Coins Nibble PinColor PinMerge Binary TerminalMoments PinSample
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    {a : Rat} (a0 : 0<a) (a1 : a≤C.leaf)
    (M : Fin g×Fin v→Bool) (y z : Fin v)

noncomputable def directionPinWeight (a : Rat) (h : A.HostHub) (j : Fin h.val.pins) :=
  J.route.pinPart (T.dTask a M y z) h j y

include a0 a1 in
theorem directionPinWeight_unit (h : A.HostHub) (j : Fin h.val.pins) :
    Box (T.directionPinWeight M y z a h j) 1 :=
  J.route.weight_box (T.dTask a M y z) (by decide) (T.dCap a0 a1 M y z) _ _

theorem directionPinWeight_supported (h : A.HostHub) (j : Fin h.val.pins) (x : Fin v) :
    J.route.pinPart (T.dTask a M y z) h j x=
      if x=y then T.directionPinWeight M y z a h j else 0 := by
  by_cases e : x=y
  · subst x; rw [ite_eq_left rfl]; rfl
  · rw [ite_eq_right e]
    unfold Routing.pinPart Routing.weight Routing.sent
    dsimp only
    split
    next some =>
      exact column_other y _ _ _ x e
    · rfl

variable {Z : List (Fin v)} {r : Nat}
    (W : FrozenHubCopies A.hub (A.actualPinPool Z r))

noncomputable def directionPinAlarm (q : TailScale) (step : q.scale*4≤1/2)
    (burn : 32*q.scale*q.scale*(A.hub.length:Rat)≤1/2) : Alarm W.stock :=
  W.fixedSignedAlarm (T.directionPinWeight M y z a) (T.directionPinWeight_unit a0 a1 M y z) y q step burn

theorem direction_pin_same_draw (q : TailScale) (step : q.scale*4≤1/2)
    (burn : 32*q.scale*q.scale*(A.hub.length:Rat)≤1/2)
    {Q : List (List W.Copy)} (paid : Joint W.stock Q)
    (seen : (T.directionPinAlarm a0 a1 M y z W q step burn).signal Q=false) :
    Box (J.route.pinned (W.allocation paid) (T.dTask a M y z)-
      W.signedSourceMean (fun h j x=>J.route.pinPart (T.dTask a M y z) h j x)) q.error := by
  have h := W.fixed_signed_pass (T.directionPinWeight M y z a)
    (T.directionPinWeight_unit a0 a1 M y z) y q step burn paid seen
  rw [J.route.signed_pin_receipt W paid]
  have eq : (fun h j x=>J.route.pinPart (T.dTask a M y z) h j x)=
      (fun h j x=>if x=y then T.directionPinWeight M y z a h j else 0) := by
    funext h j x
    exact T.directionPinWeight_supported (a:=a) M y z h j x
  rw [eq]
  exact h

variable (G : Graph v)
    (qd qs : TailScale) (stepD : qd.scale*4≤1/2) (stepS : qs.scale*4≤1/2)
    (burnD : 32*qd.scale*qd.scale*(A.hub.length:Rat)≤1/2)
    (burnS : 32*qs.scale*qs.scale*(v:Rat)≤1/2)

noncomputable def weightedPinAlarms : List (Alarm W.stock) :=
  ((List.finRange v).flatMap fun y => (List.finRange v).map fun z=>
    T.directionPinAlarm a0 a1 M y z W qd stepD burnD)++
  ((List.finRange g).flatMap fun i => (List.finRange v).map fun z=>
    T.slotPinAlarm a0 a1 G i z W qs stepS burnS)

theorem weighted_pin_alarm_checks {Q : List (List W.Copy)} (paid : Joint W.stock Q)
    (seen : ∀ a∈T.weightedPinAlarms a0 a1 M W G qd qs stepD stepS burnD burnS,a.signal Q=false) :
    (∀ y z,Box (J.route.pinned (W.allocation paid) (T.dTask a M y z)-
      W.signedSourceMean (fun h j x=>J.route.pinPart (T.dTask a M y z) h j x)) qd.error) ∧
    (∀ i z,Box (J.route.pinned (W.allocation paid) (T.sTask a G i z)-
      W.signedSourceMean (fun h j x=>J.route.pinPart (T.sTask a G i z) h j x)) qs.error) := by
  constructor
  · intro y z
    apply T.direction_pin_same_draw a0 a1 M y z W qd stepD burnD paid
    exact seen _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨y,List.mem_finRange _,
      List.mem_map_of_mem (List.mem_finRange z)⟩))
  · intro i z
    apply T.slot_pin_same_draw a0 a1 G i z W qs stepS burnS paid
    exact seen _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,
      List.mem_map_of_mem (List.mem_finRange z)⟩))

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
