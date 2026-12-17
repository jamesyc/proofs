module
public import BHPT.AtomDecompADprofile

@[expose] public section

/-! A labelled entry can have a slightly changed first law. The
constant used here is the true (arity-dependent) unscaled price;
the activated edge is already paid for in the column receipt. -/
namespace BHPT.AtomPrep.PinMerge.BulkDemand
open Coins Nibble Binary PinColor BulkPattern
variable {g v c r : Nat} {P : BulkPaint v g c}
    {I : BulkInk c} {S : AtomTemplate v g} {p ρ α : Rat}
    {st : BulkStatus v g} {σ : BulkTape v g c}
    {J : List (HubPlacement v g)} {F : SparsePalette v g}
    {L : BulkLocal S P I (rosterHome J) r p ρ}
    (T : BulkDemand L (F.ground J r) st σ)
    (U : InkSupply P I (F.ground J r) ρ) (small : ρ≤1)
    {H : List (HubPlacement v g)} {A : BulkHubOffer P H}
    (D : BulkSelection A) (h : {h // h∈H})
    (hs : st=BulkGauge.state P D.d D.k D.ω) (ht : σ=D.σ)
    (α0 : 0≤α) (rate : (v:Rat)*p≤α) (M δ e ε : Rat)

def Revised : Prop :=
  D.receipt h δ e (T.probe U small h α α0 rate) ∧
    ∃ d,ProfileNear (A.profile h.val.site) L.source.first d ∧
      D.loss h M δ e (T.tipLink U small) (α^(pins T.shape).length)
        + d*(α^(pins T.shape).length)≤ε

theorem Evidence.revised (k : T.Evidence U small D h α0 rate M δ e ε) :
    T.Revised U small D h α0 rate M δ e ε := by
  refine ⟨k.2.1,0,?_,?_⟩
  · rw [k.1]; exact ProfileNear.same _
  · rw [Rat.zero_mul,Rat.add_zero]; exact k.2.2

include α0 rate in
theorem changed_target {d : Rat} (fit : ProfileNear (A.profile h.val.site) L.source.first d) :
    Box (BulkLink.reference A h.val (unitPrice L.root L.trials T.shape)-T.target)
      (d*α^(pins T.shape).length) :=
  ProfileNear.expectation A.order fit (unitPrice L.root L.trials T.shape)
    (Rat.pow_nonneg α0) (unit_price_bound L.root L.trials L.positive T.shape T.size α rate)

variable (m : 0≤M) (cap : ∀ u,Box (A.profile h.val.site u) M)
    (e0 : 0≤e) (pos : 0≤ε)

include m cap hs ht e0 in
theorem read_changed (read : T.Revised U small D h α0 rate M δ e ε) :
    Box (D.mean h T.source-T.target) ε := by
  obtain ⟨rd,d,fit,limit⟩ := read
  have a := D.link_mean h M m cap δ e e0 (T.tipLink U small) T.leading
    (unitPrice L.root L.trials T.shape) (α^(pins T.shape).length)
    (Rat.pow_nonneg α0) (unit_price_bound L.root L.trials L.positive T.shape T.size α rate) rd
  rw [T.source_paid U small D hs ht] at a
  have g := (a.add (T.changed_target h α0 rate fit)).weaken limit
  rw [show ∀ x y z : Rat,x-y+(y-z)=x-z by intros;grind] at g
  exact g

include m cap hs ht e0 pos in
theorem signed_change (prior : Trace v) (exceptional : Prop)
    (read : T.live exceptional → 0<S.fixed → T.past prior →
      T.Revised U small D h α0 rate M δ e ε) :
    Box (D.mean h (T.increment prior exceptional)) ε := by
  exact T.stopped_mean D h ε pos prior exceptional fun live fixed past =>
    T.read_changed U small D h hs ht α0 rate M δ e ε m cap e0 (read live fixed past)

end BHPT.AtomPrep.PinMerge.BulkDemand
