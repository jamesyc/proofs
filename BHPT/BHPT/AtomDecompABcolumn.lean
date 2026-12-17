module
public import BHPT.AtomDecompABfreeze

@[expose] public section

/-! A test's dependence on labels can be arbitrary outside pin
occurrences. For a true pin owner, the relevant equality is checked
on the entire retained bank, including surplus winners. -/
namespace BHPT.AtomPrep.PinMerge.BulkReport
open Coins Nibble Binary PinSample AtomDecomposition
variable {v g c K w N r k : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {limit L : Fin g→Nat} {C z : Rat}
    {i : Fin g} {B : BulkBoard R v c} (T : BulkReport B i)
    (A : U.Scaffold v) {Z : List (Fin v)}
    (W : FrozenHubCopies A.hub (A.actualPinPool Z r))
    (raw : Fin (F i).order→Fin v→Rat)

def Matches : Prop :=
  ∀ h j a,A.pinSite h j=⟨i,a⟩ → ∀ t∈(W.fibre h).bank,
    T.post a (W.copyName t).tip=raw a (W.copyName t).tip

theorem matches_of_original (same : ∀ a∈(U i).hubs.flatMap (U i).pins,∀ u,T.post a u=raw a u) :
    T.Matches A W raw := by
  intro h j a hx t _
  have m := A.pin_site_original h j
  rw [hx] at m
  exact same a m _

theorem card_equal (ready : U.Ready L w N k z C) (cost : D.Costed w N limit)
    (crop : D.Recrop U) (bound : T.peak≤C) (same : T.Matches A W raw) :
    A.Agrees W ((PinCard.mk i raw).fee U N C) (T.scaledRow N) := by
  intro h j t m
  apply PinCard.fee_at _ _ _ _ (T.rated ready cost crop bound)
  suffices aux : ∀ u (a : Fin (F u).order),A.pinSite h j=⟨u,a⟩ →
      (PinCard.mk i raw).liftRow N u a (W.copyName t).tip=
      T.scaledRow N u a (W.copyName t).tip from aux _ _ rfl
  intro u a eq
  by_cases b : u=i
  · subst u
    simp [PinCard.liftRow,T.own_rate,same h j a eq t m]
  rw [T.other_rate _ b]
  simp [PinCard.liftRow,b]

theorem against_frozen (ready : U.Ready L w N k z C) (cost : D.Costed w N limit)
    (crop : D.Recrop U) (bound : T.peak≤C) (same : T.Matches A W raw)
    {J : List (List W.Copy)} (paid : Joint W.stock J)
    (frozen : A.Reviewed W paid N z C ⟨i,raw⟩) :
    Box (A.paidScore (W.allocation paid) (T.scaledRow N)-
      A.forecast W (T.scaledRow N)) z :=
  frozen _ (T.card_equal A W raw ready cost crop bound same)

end BHPT.AtomPrep.PinMerge.BulkReport
