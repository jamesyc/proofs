module
public import BHPT.AtomDecompAApaid

@[expose] public section

/-! A single actual ordered injection covers every prelisted report
and every compatible continuation. The latter can depend on the
injection, since only its restriction to the existing bank matters. -/
namespace BHPT.AtomPrep.PinMerge.BulkReport
open Coins Nibble Binary PinSample AtomDecomposition
variable {v g c K w N r k : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {limit L : Fin g→Nat} {C z : Rat}
    {B : BulkBoard R v c} (A : U.Scaffold v) {X : BulkHubOffer B.paint A.hub}
    (M : BulkSelection X) {Z : List (Fin v)} (eq : X.mask=A.actualPinPool Z r)

theorem simultaneous (hs : B.status=BulkGauge.state B.paint M.d M.k M.ω)
    (ht : B.tape=M.σ) (P δ e ε : Rat)
    (p0 : 0≤P) (profile : ∀ h : A.HostHub,∀ u,Box (X.profile h.val.site u) P)
    (e0 : 0≤e) (eps : 0≤ε)
    (ready : U.Ready L w N k z C) (cost : D.Costed w N limit) (crop : D.Recrop U)
    (z0 : 0<z) {ι : Type} (menu : List ι) (guest : ι→Fin g)
    (T : ∀ t,BulkReport B (guest t)) (bound : ∀ t,(T t).peak≤C)
    (prot : ∀ t∈menu,(T t).Prototype A M P δ e ε)
    (few : menu.length≤N^k) (other : List (Alarm (M.namedStock eq).stock))
    (room : (other.map Alarm.cost).sum<7/8) :
    ∃ J,∃ paid : Joint (M.namedStock eq).stock J,
      (∀ t∈menu,∀ b,A.Agrees (M.namedStock eq) ((T t).scaledRow N) b →
        Box (A.paidScore ((M.namedStock eq).allocation paid) b) (z+6*ε)) ∧
      (∀ a∈other,a.signal J=false) := by
  obtain ⟨J,paid,ok,rest⟩ := A.choose_portfolio (M.namedStock eq) menu
    (fun t => (T t).scaledRow N) (fun t => (T t).issued ready cost crop (bound t))
    z0 ready.log_min few other room
  refine ⟨J,paid,?_,rest⟩
  intro t m b same
  exact A.charged_after _ same paid (ok t m)
    ((T t).assigned_bias A M eq hs ht P δ e ε p0 profile e0 eps ready cost crop (prot t m))

end BHPT.AtomPrep.PinMerge.BulkReport
