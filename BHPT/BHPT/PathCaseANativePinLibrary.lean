module
public import BHPT.TerminalNativePinColumns
public import BHPT.PathCaseAPinAlignment

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.PinLibrary
open Coins Nibble Binary PinColor BulkPattern
variable {v g c K : Nat} {P : BulkPaint v g c} (S : PinLibrary P)
    (A : BulkHubOffer P S.roster)

/-- A true pre-enrolled pin library needs only a list of trial laws
and the original sparse palette. There is no eventual-label input. -/
theorem path_pin_library_eligible (v2 : 2≤v) (rank : K+1≤v)
    (hubs : S.roster.length≤v^3) (laws : S.writers.length≤v+1)
    (d Y W : Nat) (radius : d≤S.reach) (width : 3≤W)
    (low : ∀ h∈S.roster,v≤Y*h.pins)
    (fee : (Y:Rat)*(S.amp^3*S.floor⁻¹)≤(W:Rat)) :
    (S.columns K A).length≤v^(3*K+8) ∧
      ∀ q∈S.columns K A,q.arity+1≤W ∧ q.Calibrated W ∧ q.Far (rosterHome S.roster) d := by
  refine ⟨?_,?_⟩
  · have h := S.poly_size K A v2 hubs rank laws
    rw [show 3+(1+(1+(1+(2*K+(2+K)))))=3*K+8 by omega] at h
    exact h
  · intro q m
    rw [S.arity K A m]
    exact ⟨width,S.calibrated K A Y W low fee m,S.separated_cleared K A radius m⟩

end BHPT.AtomPrep.PinMerge.PinLibrary

namespace BHPT.AtomPrep.PinMerge.BulkReport
open Coins Nibble Binary PinColor BulkPattern AtomDecomposition
variable {v g c K w k n a r : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {B : BulkBoard R v c} (T : BulkReport B i)
    (X : U.Scaffold v) {Offer : BulkHubOffer B.paint X.hub} (M : BulkSelection Offer)
    {b H δ e ε z C : Rat} {P : LoadProfile v} {Book : RosterJointBook X.hub n a b H P}
    {L lim : Fin g→Nat} {Z : List (Fin v)}

/-- Paid pin charge from the same old reviewed draw and the same
pre-enrolled colour library, with the repaired (not un-tilted) law. -/
theorem path_pin_paid_from_library (hs : B.status=BulkGauge.state B.paint M.d M.k M.ω)
    (ht : B.tape=M.σ) (profile : Offer.profile=Book.pin.O)
    {p : Rat} (J : List (BulkWriter v p)) (listed : B.Listed J)
    (S : PinLibrary B.paint) (agree : B.library J=S)
    (seen : ∀ q∈S.columns K Offer,q.Read B.paint M.d M.k M.ω M.σ δ e)
    (mask : Offer.mask=X.actualPinPool Z r)
    (aligned : Aligned (B:=B) X Offer (PinFill.cost v a (H+b/2)))
    (b0 : 0≤b) (h1 : 1≤H+b/2) (e0 : 0≤e) (ε0 : 0≤ε)
    (thin : B.Sparse) (Y J₀ D₀ s : Nat)
    (low : ∀ h : X.HostHub,v≤Y*h.val.pins)
    (inc : ∀ u,(rosterIncidence X.hub u).length≤J₀)
    (degree : ∀ h∈X.hub,(oldNeighbors M.old h.site).length≤D₀)
    (skel : ∀ j,(M.sk j).length≤s) (z0 : 0≤M.ζ)
    (fee : M.limit Y (M.guardCap J₀ D₀ s) (3*B.radius)
      B.amp B.floor (H+b/2) e δ (PinFill.cost v a (H+b/2))≤ε)
    (ready : U.Ready L w v k z C) (cost : D.Costed w v lim) (crop : D.Recrop U)
    {q : List (List (M.namedStock mask).Copy)}
    (paid : PinSample.Joint (M.namedStock mask).stock q)
    (center : Box (B.pinDeviation X (M.namedStock mask) paid v T) z)
    (active : T.factor≠0) :
    Box (X.paidScore ((M.namedStock mask).allocation paid) (T.scaledRow v)) (z+6*ε) := by
  have h0 : 0≤H+b/2 := Rat.le_trans (by decide) h1
  have pb (h : X.HostHub) (j : Fin v) : Box (Offer.profile h.val.site j) (H+b/2) := by
    rw [profile]
    have g := Book.pin.absolute h.val.site j
    apply g.weaken
    grind
  have measured := T.observed_library X M J listed S agree seen active
  have test := T.passed X M δ e aligned measured thin low
    (M.guard_limit inc degree skel) z0 h0 e0 (PinFill.cost0 Offer.order h0) fee
  have old := T.forecast_test X M mask hs ht (H+b/2) δ e ε h0 pb e0 ε0 ready cost crop test
  unfold BulkBoard.pinDeviation at center
  have total := center.add old
  rwa [Rat.sub_add_cancel] at total

end BHPT.AtomPrep.PinMerge.BulkReport
