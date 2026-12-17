module
public import BHPT.AtomDecompZentry

@[expose] public section

/-! The unrestricted law is recovered from the full profile. In
particular, no secondary outcome is in this conditional expectation.
The past may switch the increment off; the same expectation bound
then holds without consulting the receipt. -/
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

def Evidence : Prop :=
  A.profile h.val.site=L.source.first ∧
  D.receipt h δ e (T.probe U small h α α0 rate) ∧
  D.loss h M δ e (T.tipLink U small) (α^(pins T.shape).length)≤ε

variable (m : 0≤M) (cap : ∀ u,Box (A.profile h.val.site u) M)
    (e0 : 0≤e) (pos : 0≤ε)

include m cap hs ht e0 in
theorem read_source (read : T.Evidence U small D h α0 rate M δ e ε) :
    Box (D.mean h T.source-T.target) ε := by
  obtain ⟨eq,rd,limit⟩ := read
  have a := D.link_mean h M m cap δ e e0 (T.tipLink U small) T.leading
    (unitPrice L.root L.trials T.shape) (α^(pins T.shape).length)
    (Rat.pow_nonneg α0) (unit_price_bound L.root L.trials L.positive T.shape T.size α rate) rd
  rw [T.source_paid U small D hs ht,T.reference_eq h eq] at a
  exact a.weaken limit

include pos in
/-- The same stopping rule transfers any live conditional mean bound,
whether the first law is exact or perturbed. -/
theorem stopped_mean (prior : Trace v) (exceptional : Prop)
    (bound : T.live exceptional → 0<S.fixed → T.past prior →
      Box (D.mean h T.source-T.target) ε) :
    Box (D.mean h (T.increment prior exceptional)) ε := by
  classical
  by_cases gate : T.live exceptional ∧ 0<S.fixed ∧ T.past prior
  · have id : T.increment prior exceptional = fun u => T.source u-T.target :=
      funext (fun _ => ite_eq_left gate)
    rw [id,D.mean_sub,D.mean_const]
    exact bound gate.1 gate.2.1 gate.2.2
  have id : T.increment prior exceptional = fun _ => 0 :=
    funext (fun _ => ite_eq_right gate)
  rw [id,D.mean_const]
  exact ⟨by grind,pos⟩

include m cap hs ht e0 pos in
theorem read_increment (prior : Trace v) (exceptional : Prop)
    (read : T.live exceptional → 0<S.fixed → T.past prior →
      T.Evidence U small D h α0 rate M δ e ε) :
    Box (D.mean h (T.increment prior exceptional)) ε := by
  exact T.stopped_mean D h ε pos prior exceptional fun live fixed past =>
    T.read_source U small D h hs ht α0 rate M δ e ε m cap e0 (read live fixed past)

end BHPT.AtomPrep.PinMerge.BulkDemand
