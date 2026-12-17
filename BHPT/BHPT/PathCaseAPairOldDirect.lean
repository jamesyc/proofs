module
public import BHPT.PathCaseAPairOld
public import BHPT.OldGateMenu

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun FrozenHubCopies
variable {v g K : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {T : AnchorTags v g} {a C : Rat} {f h : SourceFare F}
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {t : Nat} {L : Fin g→Nat} (base : U.Costed t v L) (dom : D.Recrop U)
    (bound : T.Bounded C) (a0 : 0≤a)
    (under : Under f (U.tariff []) a) (other : Under h (U.tariff []) a)
    (X : U.Scaffold v) {Z : List (Fin v)} {r : Nat}
    (B : FrozenHubCopies X.hub (X.actualPinPool Z r))
    {τ : Rat} (fit : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48) (τ0 : 0<τ)
    (big : priceLimit 4 24 48 τ (2*(a*C^3))≤v)

include dom in
theorem direct_fare_recrop (order : ∀ i,(D i).newOrder=(U i).newOrder) (z : Fin v) (f : SourceFare F) :
    directFareRead D T z f=directFareRead U T z f := by
  funext i x y
  unfold directFareRead directFare
  rw [dom.direct i,order i]

include base dom bound a0 under other fit τ0 big in
theorem path_pair_watch_paid {L : List (List B.Copy)} (paid : PinSample.Joint B.stock L)
    (A : NativeAnchorState U v O E) (empty : ∀ i,(A.cur.A i).1=0)
    (stay : X.extendsOld (B.allocation paid) A.cur.label)
    (order : ∀ i,(D i).newOrder=(U i).newOrder) (e : Edge v) (pass : (pairedWatch base dom bound a0 under other X B fit τ0 big e).signal L=false) :
    oldDirect A T e.high f+oldDirect A T e.low h ≤
      (v:Rat)^2*(X.skelScore (pairRead D T e f h)+X.forecast B (pairRead D T e f h)+τ) := by
  have fee := direct_pair_price base dom bound a0 under other e
  have p0 := ratio_nonneg (pair_price0 a0 bound) fit.unit_pos
  have m := (X.paid_error B (q:=dyadicScale v 4 τ τ0) fee p0 paid pass).2
  change X.paidScore (B.allocation paid) (pairRead D T e f h)-X.forecast B (pairRead D T e f h)<τ at m
  have eq : pairRead D T e f h=pairRead U T e f h := by
    unfold pairRead
    rw [direct_fare_recrop dom order e.high f,direct_fare_recrop dom order e.low h]
  have al := pair_read_at_old (f:=f) (h:=h) (T:=T) X A empty (fun _=>rfl) (B.allocation paid) stay e
    (fun i x hx y=>by rw [←eq];exact fee.hubs fit.off i x hx y)
  rw [←eq] at al
  have v2 := Rat.natCast_pos.mpr fit.unit_pos
  have sum := Rat.mul_le_mul_of_nonneg_left
    (show (((v*v:Nat):Rat))⁻¹*(oldDirect A T e.high f+oldDirect A T e.low h)≤
      X.skelScore (pairRead D T e f h)+X.forecast B (pairRead D T e f h)+τ by grind)
    (Rat.le_of_lt v2)
  rw [←Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt v2),Rat.one_mul,Rat.natCast_mul] at sum
  rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
  exact sum

end BHPT.AtomPrep.AtomDecomposition.Scaffold
