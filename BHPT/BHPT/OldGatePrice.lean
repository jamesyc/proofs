module
public import BHPT.DirectMeasured

@[expose] public section

/-! The signed direct tag on an *old* predecessor is real even when
its children are scheduled much later. Collect all their centred
reads before drawing the ordered injection, in one score per edge. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun
variable {v g K : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {T : AnchorTags v g} {a C : Rat} {f h : SourceFare F}
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {t : Nat} {L : Fin g→Nat} (base : U.Costed t v L) (dom : D.Recrop U)
    (bound : T.Bounded C) (a0 : 0≤a)
    (under : Under f (U.tariff []) a) (other : Under h (U.tariff []) a)

noncomputable def pairRead (D : AtomDecomposition F K) (T : AnchorTags v g)
    (e : Edge v) (f h : SourceFare F) : Coefficient F v :=
  fun i x y => (((v*v:Nat):Rat))⁻¹*
    (directFareRead D T e.high f i x y+directFareRead D T e.low h i x y)

include base dom bound a0 under other in
theorem direct_pair_price (e : Edge v) :
    Dominated (pairRead D T e f h) (U.tariff [.direct])
      (2*(a*C^3)/((v*v:Nat):Rat)) := by
  constructor
  intro i x y
  have pay := ((direct_fare_price e.high base dom bound under a0).column i x y).add
    ((direct_fare_price e.low base dom bound other a0).column i x y)
  have v0 := Nat.lt_of_le_of_lt (Nat.zero_le _) e.high.isLt
  have inv := Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.mul_pos v0 v0))
  have q := (show Box (((v*v:Nat):Rat))⁻¹ (((v*v:Nat):Rat))⁻¹ from ⟨by grind,Rat.le_refl⟩).mul pay
  rw [Rat.div_def,show (U.tariff [.direct] i x:Rat)*(2*(a*C^3)*(((v*v:Nat):Rat))⁻¹) =
      (((v*v:Nat):Rat))⁻¹*((U.tariff [.direct] i x:Rat)*(a*C^3)+
        (U.tariff [.direct] i x:Rat)*(a*C^3)) by grind]
  exact q

theorem pair_read_at_old (X : U.Scaffold v) {Z : List (Fin v)} {r : Nat}
    (A : NativeAnchorState D v O E) (empty : ∀ i,(A.cur.A i).1=0)
    (same : ∀ i,(D i).old=(U i).old)
    (P : ActualHubAllocation X.hub (X.actualPinPool Z r))
    (stay : X.extendsOld P A.cur.label)
    (e : Edge v) (silent : ∀ i,∀ x∈(U i).hubs,∀ y,pairRead D T e f h i x y=0) :
    (((v*v:Nat):Rat))⁻¹*(oldDirect A T e.high f+oldDirect A T e.low h)=
      X.skelScore (pairRead D T e f h)+X.paidScore P (pairRead D T e f h) := by
  rw [←old_receipt X A.cur empty same P stay silent,oldDirect,oldDirect,
    ←rat_sum_map_add,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [AnchorTopology.placedIDs,empty i,List.take_zero,List.append_nil,
    ←rat_sum_map_add,←rat_sum_map_scale]
  rfl

variable (X : U.Scaffold v) {Z : List (Fin v)} {r : Nat}
    (B : FrozenHubCopies X.hub (X.actualPinPool Z r))
    {τ : Rat} (fit : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48) (τ0 : 0<τ)
    (big : priceLimit 4 24 48 τ (2*(a*C^3))≤v)

theorem pair_price0 (a0 : 0≤a) (bound : T.Bounded C) : 0≤2*(a*C^3) :=
  Rat.mul_nonneg (by decide) (Rat.mul_nonneg a0 (Rat.pow_nonneg
    (Rat.le_trans (by decide) bound.one)))

noncomputable def pairedWatch (e : Edge v) : PinSample.Alarm B.stock :=
  B.signedWatch (X.pricedPins (direct_pair_price base dom bound a0 under other e)
    (ratio_nonneg (pair_price0 a0 bound) fit.unit_pos)) (dyadicScale v 4 τ τ0)
      (X.priced_safe fit (pair_price0 a0 bound) τ0 (direct_pair_price base dom bound a0 under other e) big)

include base dom bound a0 under other fit τ0 big in
theorem paired_watch_paid {L : List (List B.Copy)} (paid : PinSample.Joint B.stock L)
    (A : NativeAnchorState D v O E) (empty : ∀ i,(A.cur.A i).1=0)
    (same : ∀ i,(D i).old=(U i).old) (stay : X.extendsOld (B.allocation paid) A.cur.label)
    (e : Edge v) (pass : (pairedWatch base dom bound a0 under other X B fit τ0 big e).signal L=false) :
    oldDirect A T e.high f+oldDirect A T e.low h ≤
      (v:Rat)^2*(X.skelScore (pairRead D T e f h)+X.forecast B (pairRead D T e f h)+τ) := by
  have price := direct_pair_price base dom bound a0 under other e
  have p0 := ratio_nonneg (pair_price0 a0 bound) fit.unit_pos
  have m := (X.paid_error B (q:=dyadicScale v 4 τ τ0) price p0 paid pass).2
  change X.paidScore (B.allocation paid) (pairRead D T e f h)-X.forecast B (pairRead D T e f h)<τ at m
  have v2 := Rat.natCast_pos.mpr fit.unit_pos
  have al := pair_read_at_old X A empty same _ stay e (price.hubs fit.off)
  have sum := Rat.mul_le_mul_of_nonneg_left
    (show (((v*v:Nat):Rat))⁻¹*(oldDirect A T e.high f+oldDirect A T e.low h)≤
      X.skelScore (pairRead D T e f h)+X.forecast B (pairRead D T e f h)+τ by grind)
      (Rat.le_of_lt v2)
  rw [←Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt v2),Rat.one_mul,
    Rat.natCast_mul] at sum
  rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
  exact sum

end BHPT.AtomPrep.AtomDecomposition.Scaffold
