module
public import BHPT.PathChestReturn

@[expose] public section

/-! Exact rational decomposition of any bounded matrix with zero
row and column sums into four-cycles of the ACTUAL support.
The formula is linear, with no denominator depending on the
matrix entries. -/
namespace BHPT.PathCase.Engine.Linear
variable {α β : Type} {L : List α} {M : List β}
  {G : α → β → Bool} {u e : Rat} {R : α → β → Rat}

def squareRate (e u : Rat) := e*u*u + 2*(e*u*u)*u

def fourCycles (L : List α) (M : List β) (G : α → β → Bool) (R : α → β → Rat) :=
  together (average M (shift L M G R))
    (reflectBack L M G (fun t => moved L M (shift L M G R t)))

theorem Joint.decompose (p : Joint L M G u) (q : Kernel L M G e R) :
    Squares L M G (squareRate e u) (fourCycles L M G R) :=
  (mean_squares p.right (p.shift_squares q)).add
    (p.back_squares (p.shift_moved q) (p.gained (R:=R)))

theorem Joint.recover (p : Joint L M G u) (q : Kernel L M G e R)
    (x : α) (hx : x ∈ L) (y : β) (hy : y ∈ M) :
    shadow L M (fourCycles L M G R) x y = R x y := by
  rw [fourCycles,shadow_together,shadow_average,p.back_shadow (p.shift_moved q) x hx y hy]
  have g := mean_eq (N:=M) (f:=fun t => shadow L M (shift L M G R t) x y)
    (g:=fun t => R x y - moved L M (shift L M G R t) x y) (by
      intro t ht
      rw [shadow_eq,p.shift_first q t ht x hx y hy])
  rw [g,mean_sub,mean_const p.right]; grind

end BHPT.PathCase.Engine.Linear
