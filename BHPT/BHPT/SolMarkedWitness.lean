module
public import BHPT.TerminalProtectedJointStock
public import BHPT.TerminalMarkedPinRead
public import BHPT.AtomDecompBAwitness

@[expose] public section

/-! The terminal neighborhood test is one-sided. In particular the
ordered injection need only pass its actual lower alarm; it need
not also approximate the same ideal parent law from above. -/
namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Binary Coins Nibble PinMerge TerminalMoments PinColor
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    (I : D.Installed v) {Z : List (Fin v)} {r : Nat}
    (O : ActualHubAllocation A.hub (A.actualPinPool Z r))
    (W : PaidOrdinaryAtoms (R.table I.label I.slotOK I.edgeOK))

include T in
theorem paid_witness_from_lower (p δ Lpin Lord : Rat) (p0 : 0≤p)
    (agree : ∀ i,∀ x∈(U i).old,I.label i x=A.oldLabel O i x)
    {M allow : Fin g×Fin v→Bool} (t : EdgeTag v)
    (damage : ∀ i,t.arc.2∉A.occupied i→M (i,t.arc.2)=true→allow (i,t.arc.2)=true)
    (pin : J.pinGoal (jMean D p t.arc.1)-Lpin ≤ J.route.pinned O (jTask D M t.arc.1 t.arc.2))
    (ordinary : J.atomGoal (jMean D p t.arc.1)-Lord ≤
      J.route.matched R I W (jTask D M t.arc.1 t.arc.2))
    (space : δ*(v:Rat)+(A.columnCap:Rat)+Lpin+Lord≤C.leaf*J.b*p/3*(v:Rat)) :
    δ*(v:Rat)≤((guestsAt (Leaf.requests (I.layout.frame (R.pay W))) allow t).length:Rat) := by
  have h : J.goal (jMean D p t.arc.1)-Lpin-Lord≤
      Routing.tally (jTask D M t.arc.1 t.arc.2) (I.ledger (R.pay W)) := by
    rw [J.route.transfer R I O W _ J.same agree,J.estimates]
    grind
  rw [jTask,column_is_J (D:=D) _ rfl] at h
  rw [←I.queue (R.pay W)]
  have k := positive_guest_transfer (I.ledger (R.pay W)) t allow M (A.occupiedBy t.arc.2)
    (fun i hi => damage i (fun m =>
      hi (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true m⟩)))
  have c := Rat.natCast_le_natCast.mpr (A.occupied_at t.arc.2)
  have f := T.mean_floor p0 t.arc.1
  grind

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Binary Coins Nibble PinMerge PinSample TerminalMoments PinColor
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B₀ : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B₀ C)
    (I : D.Installed v) {Z : List (Fin v)} {r : Nat}
    (B : FrozenHubCopies A.hub (A.actualPinPool Z r))
    {L : List (List B.Copy)} (paid : Joint B.stock L)
    (W : PaidOrdinaryAtoms (R.table I.label I.slotOK I.edgeOK))

include T in
/-- Read the very same protected bit in both the pin and atom ledgers.
Then a preserved terminal reserve and the actual old damage list give
the legal guest degree for the realized oriented edge. -/
theorem paid_diagonal_of_marked_reads (p δ ε Epin Eord : Rat) (p0 : 0≤p)
    (agree : ∀ i,∀ x∈(U i).old,I.label i x=A.oldLabel (B.allocation paid) i x)
    {G : Graph v} {allow : Fin g×Fin v→Bool}
    (stock : ProtectedSurvival B.keep G allow)
    (mask : ∀ i,stock.masked i⊆A.occupied i)
    (t : EdgeTag v)
    (pin : B.fixedDrift (J.pinMarkWeight B.keep t.arc.2) t.arc.1-ε*(v:Rat)-1 <
        J.route.pinned (B.allocation paid)
          (protectedSurvey (D:=D) B.keep t.arc.1 t.arc.2 (fun _=>1)
            (fun _=>⟨by decide,Rat.le_refl⟩) p).q)
    (center : J.pinGoal (jMean D p t.arc.1)-Epin≤
      B.fixedDrift (J.pinMarkWeight B.keep t.arc.2) t.arc.1)
    (ordinary : Box (J.route.matched R I W
        (protectedSurvey (D:=D) B.keep t.arc.1 t.arc.2 (fun _=>1)
          (fun _=>⟨by decide,Rat.le_refl⟩) p).q-J.atomGoal (jMean D p t.arc.1)) Eord)
    (space : δ*(v:Rat)+(A.columnCap:Rat)+(Epin+ε*(v:Rat)+1)+Eord≤C.leaf*J.b*p/3*(v:Rat)) :
    δ*(v:Rat)≤((guestsAt (Leaf.requests (I.layout.frame (R.pay W))) allow t).length:Rat) := by
  let M : Fin g×Fin v→Bool := fun s => !(B.keep (guestSlotPort s.1 s.2))
  apply T.paid_witness_from_lower I (B.allocation paid) W p δ (Epin+ε*(v:Rat)+1) Eord
    p0 agree (M:=M) t _ _ _ space
  · intro i out h
    exact stock.slot _ _ (by simpa only [M,Bool.not_eq_true'] using h) (fun m => out (mask i m))
  · change _ < J.route.pinned (B.allocation paid) (jTask D M t.arc.1 t.arc.2) at pin
    grind
  · change Box (J.route.matched R I W (jTask D M t.arc.1 t.arc.2)-
      J.atomGoal (jMean D p t.arc.1)) Eord at ordinary
    have a := ordinary.1
    grind

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
