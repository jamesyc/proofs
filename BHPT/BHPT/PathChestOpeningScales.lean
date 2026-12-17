module
public import BHPT.PathChestActiveBudgets

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep

variable {c d k b : Nat}


/-! A seed is the finite interface to the common branch. The numbers
c, d, k respectively control the initial bare-path ratio 1/(162c),
an arbitrary common protection allowance 1/d, and a second padding
or kernel allowance 1/k. The statements about d and k are
cross-multiplied so that even zero is harmless. -/

def budgetBase (c d k : Nat) := max (100000000*c) (10000 * max 1 (max d k))

def menuInv (u v w : Nat) := (2*u)*((8*v*w)*(8*v*w))

def commonInv (u : Nat) := 2*((2*u)*(2*u))

def testScale (u v w : Nat) := scaleFor (2*u) (2*v) (2*w)

def reserveInv (u v w : Nat) :=
  max (20*w) (max (100 * menuInv u v w) (6 * precisionE (testScale u v w)))

def errorInv (u v w f : Nat) :=
  max (routeDenom (menuInv u v w) (commonInv u) f)
    (10000 * menuInv u v w * ((2*u)*(2*u)) * ((2*f)*(2*f)))

/-- Rational scales chosen **before** the host order, with room
for arbitrary further decreases in later coefficients. -/
structure Orders (c d k : Nat) where
  u : Nat
  v : Nat
  w : Nat
  f : Nat
  z : Nat
  small : budgetBase c d k ≤ u
  rare : 100*((2*u)*(2*u)) ≤ v
  sparse : 20000*v ≤ w
  separated : reserveInv u v w ≤ f
  accurate : errorInv u v w f ≤ z

/-- The scale choice itself uses no existential selection. -/
def standardOrders (c d k : Nat) : Orders c d k :=
  let u := budgetBase c d k
  let v := 100*((2*u)*(2*u))
  let w := 20000*v
  let f := reserveInv u v w
  ⟨u,v,w,f,errorInv u v w f,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,
    Nat.le_refl _,Nat.le_refl _⟩

end BHPT.PathCase.StageG
