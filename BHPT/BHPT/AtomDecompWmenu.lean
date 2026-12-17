module
public import BHPT.AtomDecompWcost

@[expose] public section

/-! The simultaneous portfolio is indexed before the joint draw.
The conditional center is the normalized mean on the *selected*
physical bank. All source observables in a menu can have different
width arrays and scales. -/
namespace BHPT.AtomPrep.AtomDecomposition
open PinMerge PinSample Nibble
variable {g K v N e : Nat} {F : Family g} {U : AtomDecomposition F K}
    {z : Rat}

structure Commission (U : AtomDecomposition F K) (N e : Nat) (z : Rat)
    (b : Scaffold.Coefficient F v) where
  w : ChargeRow F
  unit : Nat
  base : Nat
  budget : Nat
  scalar : Rat
  positive : 0≤scalar
  row : U.RowPrice w N unit base budget
  paid : Dominated b w (scalar/(unit:Rat))
  enough : priceLimit e base budget z scalar≤N

namespace Scaffold
variable (A : U.Scaffold v) {Z : List (Fin v)} {r : Nat}
    (B : FrozenHubCopies A.hub (A.actualPinPool Z r))
    {b : Coefficient F v}

noncomputable def commit (s : U.Commission N e z b) : PinArray A.hub :=
  A.pricedPins s.paid (ratio_nonneg s.positive s.row.unit_pos)

theorem ready (s : U.Commission N e z b) (z0 : 0<z) :
    (A.commit s).Safe (dyadicScale N e z z0) :=
  A.priced_safe s.row s.positive z0 s.paid s.enough

theorem choose_portfolio {ι : Type} (T : List ι) (f : ι→Coefficient F v)
    (s : ∀ t,U.Commission N e z (f t)) (z0 : 0<z) (big : 16≤N.log2)
    (few : T.length≤N^e) (other : List (Alarm B.stock))
    (room : (other.map Alarm.cost).sum<7/8) :
    ∃ L,∃ paid : Joint B.stock L,
      (∀ t∈T,-z<A.paidScore (B.allocation paid) (f t)-A.forecast B (f t) ∧
        A.paidScore (B.allocation paid) (f t)-A.forecast B (f t)<z) ∧
      (∀ a∈other,a.signal L=false) := by
  let p := fun t => A.commit (s t)
  let q := dyadicScale N e z z0
  apply B.choose_signed T p (fun _ => q) (fun t => A.ready (s t) z0) other
  rw [Coins.rat_sum_const]
  have cost : (T.length:Rat)*(q.loss+q.loss)≤1/8 := Meter.poly_price big few z0
  grind

end Scaffold
end BHPT.AtomPrep.AtomDecomposition
