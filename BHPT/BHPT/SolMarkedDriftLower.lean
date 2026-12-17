module
public import BHPT.SolMarkedPinCenter

@[expose] public section

/-! Transfer a signed protected-pin forecast on the nominal quota
to the actual ordered copy denominator without dropping the old
pin labels or assuming a two-sided mark alarm. -/
namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Binary Coins Nibble PinMerge PinSample TerminalMoments PinColor
variable {g v K n c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} (J : TipBook R A n)
    {P : BulkPaint v g c} (O : BulkHubOffer P A.hub)

theorem marked_drift_lower_of_nominal (M : BulkSelection O)
    {mask : HubPlacement v g→Fin v→Bool} (same : O.mask=mask)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence A.hub x).length≤D₀)
    (tag : Fin c) (y x : Fin v) (p G τ I : Rat)
    (G0 : 0≤G) (τ0 : 0≤τ) (I0 : 0≤I) (ζ0 : 0≤M.ζ)
    (cap : J.pinGoal (jMean D p y)≤I)
    (read : let col := (J.markedPinPrice O M.k x).column O.order O.unique D₀ degree tag y
      (1+M.ζ)*(J.pinGoal (jMean D p y)-G)-τ≤
        (v:Rat)*scoreOf (col.late P M.d M.k M.ω) M.σ) :
    J.pinGoal (jMean D p y)-((1+M.ζ)*G+τ+M.ζ*I) ≤
      (M.namedStock same).fixedDrift (J.pinMarkWeight M.k x) y := by
  let E := J.pinGoal (jMean D p y)
  let b := (M.namedStock same).fixedDrift (J.pinMarkWeight M.k x) y
  let a := (1+M.ζ)*G+τ
  let debt := a+M.ζ*I
  have fact := (J.marked_pin_drift_from_column O M same D₀ degree tag y x).2
  have t : (1+M.ζ)*E-a≤(1+2*M.ζ)*b := by
    have k := Rat.le_trans read fact
    dsimp only [E,a,b]
    grind
  have u := Rat.mul_le_mul_of_nonneg_left cap ζ0
  have a0 : 0≤a := Rat.add_nonneg (Rat.mul_nonneg (by grind) G0) τ0
  have debt0 : 0≤debt := Rat.add_nonneg a0 (Rat.mul_nonneg ζ0 I0)
  apply Rat.le_of_mul_le_mul_right _ (show 0<1+2*M.ζ by grind)
  change (E-debt)*(1+2*M.ζ)≤b*(1+2*M.ζ)
  have v := Rat.mul_nonneg debt0 (show 0≤2*M.ζ by grind)
  dsimp only [debt] at *
  change E≤I at cap
  change M.ζ*E≤M.ζ*I at u
  grind

end BHPT.AtomPrep.AtomDecomposition.TipBook
