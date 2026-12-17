module
public import BHPT.AtomDecompABcard

@[expose] public section

/-! Freeze an arbitrary polynomial list of clipped rows. A later
extension must agree on all eligible winning labels of each pin,
never just on the actually drawn labels. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Coins PinMerge PinSample Nibble
variable {v g K r : Nat} {F : Family g} {U : AtomDecomposition F K}
    (A : U.Scaffold v) {Z : List (Fin v)}
    (W : FrozenHubCopies A.hub (A.actualPinPool Z r))

theorem forecast_agrees {b b' : Coefficient F v} (same : A.Agrees W b b') :
    A.forecast W b=A.forecast W b' := by
  unfold forecast
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  apply congrArg (fun q : Rat => q * (((W.fibre h).bank.length:Rat)⁻¹))
  apply congrArg List.sum
  exact List.map_congr_left (same h j)

def Reviewed {J : List (List W.Copy)} (paid : Joint W.stock J) (N : Nat) (z C : Rat)
    (q : PinCard F v) : Prop :=
  ∀ b,A.Agrees W (q.fee U N C) b →
    Box (A.paidScore (W.allocation paid) b-A.forecast W b) z

theorem review {L : Fin g→Nat} {t N k : Nat} {z C : Rat}
    (ready : U.Ready L t N k z C) (z0 : 0<z)
    {ι : Type} (menu : List ι) (card : ι→PinCard F v)
    (few : menu.length≤N^k) (other : List (Alarm W.stock))
    (room : (other.map Alarm.cost).sum<7/8) :
    ∃ J,∃ paid : Joint W.stock J,
      (∀ t∈menu,A.Reviewed W paid N z C (card t)) ∧
      (∀ a∈other,a.signal J=false) := by
  obtain ⟨J,paid,ok,rest⟩ := A.choose_portfolio W menu
    (fun t => (card t).fee U N C) (fun t => (card t).submit ready) z0 ready.log_min few other room
  refine ⟨J,paid,?_,rest⟩
  intro t m b same
  rw [←A.paid_agrees W same paid,←A.forecast_agrees W same]
  exact ⟨Rat.le_of_lt (ok t m).1,Rat.le_of_lt (ok t m).2⟩

end BHPT.AtomPrep.AtomDecomposition.Scaffold
