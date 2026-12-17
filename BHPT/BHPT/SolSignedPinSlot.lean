module
public import BHPT.SolSignedPinSource
public import BHPT.SolSlotCatalogue
public import BHPT.AtomDecompVwatch

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Coins Nibble PinColor PinMerge Binary TerminalMoments PinSample
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    {a : Rat} (a0 : 0<a) (a1 : a≤C.leaf)
    (G : Graph v) (i : Fin g) (z : Fin v)

/-- Pin part of I(slot) only has unit-width cards for the selected
guest. The rest of the joint injection remains present with zero
weight, so no outcome is conditioned on this test. -/
noncomputable def slotPinArray : PinArray A.hub where
  read h j y := J.route.pinPart (T.sTask a G i z) h j y
  width h _ := if h.val.guest=i then 1 else 0
  positive h _ := by split <;> decide
  credit h j y := by
    by_cases good : h.val.guest=i
    · rw [ite_eq_left good]
      exact J.route.weight_box (T.sTask a G i z) (by decide) (T.sCap a0 a1 G i z) _ _
    · rw [ite_eq_right good]
      unfold Routing.pinPart Routing.weight Routing.sent
      dsimp only
      split
      next owner =>
        have guest := J.route.owner_guest (Classical.choose owner)
        rw [Classical.choose_spec owner] at guest
        change (A.pinSite h j).1=D.treeOf (Classical.choose owner) at guest
        have neq : D.treeOf (Classical.choose owner)≠i := fun eq=>good ((A.hub_guest h).trans (guest.trans eq))
        unfold sTask lane
        rw [ite_eq_right neq]
        exact ⟨by decide,by decide⟩
      · exact ⟨by decide,by decide⟩

theorem slot_pin_cost :
    (T.slotPinArray a0 a1 G i z).squareCost=(guestPinLoad A.hub i:Rat) := by
  unfold PinArray.squareCost guestPinLoad
  rw [cast_sum_nat,List.map_map]
  simp only [Function.comp_def]
  rw [←List.attach_map_val (l:=A.hub)
    (f:=fun h=>((if h.guest=i then h.pins else 0:Nat):Rat))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  change ((List.finRange h.val.pins).map
    (fun _=> (if h.val.guest=i then (1:Rat) else 0)*(if h.val.guest=i then 1 else 0))).sum=_
  by_cases e : h.val.guest=i
  · simp only [ite_eq_left e,rat_sum_const,List.length_finRange,Rat.mul_one]
  · simp only [ite_eq_right e,rat_sum_const,List.length_finRange,Rat.mul_zero,Rat.natCast_ofNat]

theorem slot_pin_safe (q : TailScale) (small : q.scale*4≤1/2)
    (variance : 32*q.scale*q.scale*(v:Rat)≤1/2) :
    (T.slotPinArray a0 a1 G i z).Safe q := by
  constructor
  · intro h j
    change q.scale*(4*(if h.val.guest=i then (1:Rat) else 0))≤1/2
    split
    · rwa [Rat.mul_one]
    · rw [Rat.mul_zero,Rat.mul_zero]
      decide +kernel
  · rw [T.slot_pin_cost a0 a1 G i z]
    have geom := A.seat_count J.sound J.same i
    have size := J.size i
    have ord := J.order
    have bound : guestPinLoad A.hub i≤v := by omega
    have pos : 0≤32*q.scale*q.scale :=
      Rat.mul_nonneg (Rat.mul_nonneg (by decide) q.scale0) q.scale0
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr bound) pos) variance

variable {Z : List (Fin v)} {r : Nat}
  (W : FrozenHubCopies A.hub (A.actualPinPool Z r))

noncomputable def slotPinAlarm (q : TailScale) (small : q.scale*4≤1/2)
    (variance : 32*q.scale*q.scale*(v:Rat)≤1/2) : Alarm W.stock :=
  W.signedWatch (T.slotPinArray a0 a1 G i z) q (T.slot_pin_safe a0 a1 G i z q small variance)

theorem slot_pin_same_draw (q : TailScale) (small : q.scale*4≤1/2)
    (variance : 32*q.scale*q.scale*(v:Rat)≤1/2)
    {Q : List (List W.Copy)} (paid : Joint W.stock Q)
    (seen : (T.slotPinAlarm a0 a1 G i z W q small variance).signal Q=false) :
    Box (J.route.pinned (W.allocation paid) (T.sTask a G i z)-
      W.signedSourceMean (fun h j y=>J.route.pinPart (T.sTask a G i z) h j y)) q.error :=
  let h := W.paid_control paid seen
  ⟨Rat.le_of_lt h.1,Rat.le_of_lt h.2⟩

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
