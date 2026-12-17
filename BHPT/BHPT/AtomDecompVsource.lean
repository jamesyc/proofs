module
public import BHPT.AtomDecompVwatch

@[expose] public section

/-! Plug in the genuine original pin of each position, not an
independently chosen proxy. The right hand side never looks at
which physical copies are used by the eventual ordered injection. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open PinMerge PinSample Nibble
variable {g K v r : Nat} {F : Family g} {U : AtomDecomposition F K}
    (A : U.Scaffold v) {b : Coefficient F v} {w : ChargeRow F} {C : Rat}
    {Z : List (Fin v)}

noncomputable def pricedPins (d : Dominated b w C) (c : 0≤C) : PinArray A.hub where
  read h j := b (A.pinSite h j).1 (A.pinSite h j).2
  width h j := (A.pinRow w h j:Rat)*C
  positive _ _ := Rat.mul_nonneg Rat.natCast_nonneg c
  credit _ _ _ := d.column _ _ _

variable (B : FrozenHubCopies A.hub (A.actualPinPool Z r))

noncomputable def forecast (b : Coefficient F v) :=
  (A.hub.attach.map fun h => ((List.finRange h.val.pins).map fun j =>
    ((B.fibre h).bank.map fun k =>
      b (A.pinSite h j).1 (A.pinSite h j).2 (B.copyName k).tip).sum*
        ((B.fibre h).bank.length:Rat)⁻¹).sum).sum

theorem price_exact (d : Dominated b w C) (c : 0≤C) :
    jointMean B.stock (B.factual (A.pricedPins d c))=A.forecast B b :=
  B.conditional_mean (A.pricedPins d c)

theorem price_paid (d : Dominated b w C) (c : 0≤C) {L : List (List B.Copy)}
    (paid : Joint B.stock L) :
    B.factual (A.pricedPins d c) L=A.paidScore (B.allocation paid) b :=
  B.factual_paid _ paid

theorem paid_error {q : TailScale} (d : Dominated b w C) (c : 0≤C)
    {L : List (List B.Copy)} (paid : Joint B.stock L)
    (ok : B.signedAlarm (A.pricedPins d c) q L=false) :
    -q.error<A.paidScore (B.allocation paid) b-A.forecast B b ∧
      A.paidScore (B.allocation paid) b-A.forecast B b<q.error :=
  B.paid_control paid ok

theorem all_error {q : TailScale} (d : Dominated b w C) (c : 0≤C)
    {L : List (List B.Copy)} (paid : Joint B.stock L) (none : U.offHubs w)
    {label : (i : Fin g)→Fin (F i).order→Fin v}
    (keep : A.extendsOld (B.allocation paid) label)
    (ok : B.signedAlarm (A.pricedPins d c) q L=false) :
    let x := ((List.finRange g).map fun i => ((U i).anchors.map fun z => b i z (label i z)).sum).sum
    let y := A.skelScore b+A.forecast B b+newScore U b label
    (-q.error)<x-y ∧ x-y<q.error := by
  dsimp only
  rw [d.at_labels A (B.allocation paid) none keep]
  have t := A.paid_error B d c paid ok
  constructor <;> grind

end BHPT.AtomPrep.AtomDecomposition.Scaffold
