module
public import BHPT.PathChestPackingFromE

@[expose] public section

namespace BHPT.PathCase.StageG
variable {b j r g n t W N k : Nat} {L : SideLayout b}
  {G H : Graph (hostOrder b)} {S : List (Fin j × Fin b)}
  {M : Fin j → List (Fin (hostOrder b))} {J : FProgram (hostOrder b) g n}

variable {m : Nat} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {A : Exterior C b}

variable {u v w f : Nat}

/-- Explicit specialization to the rounded sizes before E, with
a closed (possibly very large) finite launch threshold. -/
theorem rounded_packing (J : FProgram (hostOrder b) (hostOrder b/f) n)
    {S : List (Fin (hostOrder b/w) × Fin b)}
    {M : Fin (hostOrder b/w) → List (Fin (hostOrder b))}
    (K : EFrame J L S M G A) (menu : MenuE J L G S)
    (hu : 2 ≤ u) (hv : 100*((2*u)*(2*u)) ≤ v) (hw : 3 ≤ w)
    (hf : 6*precisionE (scaleFor (2*u) (2*v) (2*w)) ≤ f)
    (large : floorLaunch u v w ≤ b)
    (measured : Readout L G S M (hostOrder b/v-1) (hostOrder b/u)
      (scaleFor (2*u) (2*v) (2*w))) : Nonempty (Packing b Fam) :=
  native_packing K menu (floor_native hu hv hw hf large)
    (Nat.le_trans (Nat.le_max_right ..) large) measured

end BHPT.PathCase.StageG
