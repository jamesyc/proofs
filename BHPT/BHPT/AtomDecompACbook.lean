module
public import BHPT.AtomDecompACbudget

@[expose] public section

/-! Choose the real ordered injection once. Fixed slot tests,
internal directed edges of either orientation, and companion alarms
refer to this same outcome. -/
namespace BHPT.AtomPrep.PinMerge.BulkSeed
open Coins Nibble PinSample AtomDecomposition
variable {v g c K w N r d : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {L : Fin g→Nat} {C z : Rat}
    (S : BulkSeed R v c) (A : U.Scaffold v)
    {Z : List (Fin v)} (W : FrozenHubCopies A.hub (A.actualPinPool Z r))

structure Passed (V : Tests R v) (N : Nat) (z C : Rat)
    {J : List (List W.Copy)} (paid : Joint W.stock J) : Prop where
  one : ∀ i y,∀ q∈V y,A.Reviewed W paid N z C (S.slotCard i y q)
  two : ∀ i y u,A.Reviewed W paid N z C (S.pairCard i y u)

theorem take_all (V : Tests R v) (ready : U.Ready L w N (d+5) z C)
    (n : 2≤N) (hosts : v≤N) (width : ∀ y,(V y).length≤N^d)
    (z0 : 0<z) (other : List (Alarm W.stock))
    (room : (other.map Alarm.cost).sum<7/8) :
    ∃ J,∃ paid : Joint W.stock J,S.Passed A W V N z C paid ∧
      (∀ a∈other,a.signal J=false) := by
  obtain ⟨J,paid,ok,left⟩ := A.review W ready z0 (S.inventory V) id
    (S.polynomial V n ready.few hosts width) other room
  exact ⟨J,paid,⟨fun i y q m => ok _ (S.slot_member V i y m),
    fun i y u => ok _ (S.pair_member V i y u)⟩,left⟩

end BHPT.AtomPrep.PinMerge.BulkSeed
