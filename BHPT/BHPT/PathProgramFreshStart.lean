module
public import BHPT.PathProgramFreshInputs
public import BHPT.PhysicalChargeStrict

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary FamilyAnchorState NativeAnchorRun
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (c0 : 0<c) (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (M : BulkSelection (A.offer c0 B T))
local notation "N" => (hostOrder n)
local notation "r" => A.X.bound.radius
local notation "Charge" => (pathFreshScale c a)
set_option quotPrecheck false
local notation "Bank" => (M.namedStock (show (A.offer c0 B T).mask=A.X.actualPinPool A.J.pin.exceptional r from rfl))

/-- The checked initial load on the common old tape implies the true
starting state is admissible at the same cap used by the post-pin tax. -/
theorem fresh_start {q : List (List (Bank).Copy)} (paid : PinSample.Joint (Bank).stock q)
    (pair L : Nat) (w0 : 0<w) (L0 : 0<L) (cheap : L≤logPower N)
    (rich : (8+3*loadMultiple Charge)*L≤w)
    (old : ∀ y,w*labelMultiplicity (A.X.initialCharges ((Bank).allocation paid)) y≤
      (8+loadMultiple (pathSamplerCost c))*N) :
    let cap := thinLoad N L
    ((A.X.chargedAnchors ((Bank).allocation paid) r pair cap).ShortReady A.X.hub r pair cap cap) ∧
    (topCut w K N+1≤cap) ∧
    (∀ y,w*labelMultiplicity (A.X.initialCharges ((Bank).allocation paid)) y≤(8+loadMultiple Charge)*N) ∧
      (8+loadMultiple Charge)*N+taxLimit N Charge≤w*cap := by
  intro cap
  have solv := tax_afford (v:=N) (c:=Charge) L0 rich
  have actual y := Nat.le_trans (old y) (old_charge_within_fresh N c a)
  have bound y : labelMultiplicity (A.X.initialCharges ((Bank).allocation paid)) y≤cap+cap := by
    apply Nat.le_of_mul_le_mul_left _ w0
    exact Nat.le_trans (actual y) (Nat.le_trans
      (Nat.le_add_right ..) (Nat.le_trans solv (Nat.mul_le_mul_left _ (Nat.le_add_right ..))))
  exact ⟨A.X.original_ready_start ((Bank).allocation paid) pair cap cap rfl bound,
    light_charge L0 cheap A.frame.sc,actual,solv⟩

end BHPT.AtomPrep.Parity.PathOpening
