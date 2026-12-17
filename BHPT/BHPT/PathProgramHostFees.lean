module
public import BHPT.PathProgramWindowMesh
public import BHPT.PathProgramNativeObservers
public import BHPT.PathCaseAHostLedger

@[expose] public section

namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorState
open Decomp AtomDecomposition Binary PinMerge
variable {v g K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {O : Fin g→List (Fin v)} {E : List (Edge v)} {Y : NativeAnchorState D v O E}

/-- Once the actual tax sample is paid, the broad host cap is strict.
Do not retain the extra allowance used during the construction. -/
theorem priced_zero_of_strict {b : Nat} (p : Y.Priced b)
    (strict : ∀ y,labelMultiplicity Y.cur.S.charges y<Y.cur.S.hostCap) : Y.Priced 0 :=
  ⟨p.links,p.ordered,p.stocks,fun y=>Nat.le_of_lt (strict y)⟩
end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorState

namespace BHPT.AtomPrep.Parity
open Coins Decomp Decomp.Stage PinMerge Nibble
variable {v L H : Nat} {τ factor h : Rat}

/-- The same thin divisor chosen before K pays the conservative
public link coefficient against the *actual* final strict host cap. -/
theorem path_thin_link_charge (τ0 : 0<τ) (factor0 : 0≤factor)
    (Llarge : thinFactor (τ/4) factor τ≤L) (vL : L≤v) :
    factor*(thinLoad v L:Rat)≤(v:Rat)*(τ/16) := by
  obtain ⟨L0,_,c⟩ := thin_factor_spec (by grind only : 0<τ/4) factor0 τ0 Llarge
  have a := Rat.natCast_le_natCast.mpr (thin_bounds L0 vL).2.2
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at a
  have x := Rat.mul_le_mul_of_nonneg_left a factor0
  have y := Rat.mul_le_mul_of_nonneg_right c (Rat.natCast_nonneg (a:=v))
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr L0)
  have q : (τ/16)*(16:Rat)=τ := Rat.div_mul_cancel (by decide)
  grind only

theorem path_thin_host_bill {d p : Rat} (τ0 : 0<τ) (factor0 : 0≤factor)
    (Llarge : thinFactor (τ/4) factor τ≤L) (vL : L≤v)
    (pCap : p≤factor) (roleCap : d≤quote (h/2) (H:Rat)) (h0 : 0<h) (τh : τ≤h) :
    d*((H:Rat)*(v:Rat))+p*(thinLoad v L:Rat)≤(v:Rat)*h := by
  have pri := (quote_spec (Rat.mul_pos h0 (Rat.inv_pos.mpr (by decide)) : 0<h/2) (Rat.natCast_nonneg (a:=H))).2.2 _ roleCap
  have duty := Rat.mul_le_mul_of_nonneg_right pri (Rat.natCast_nonneg (a:=v))
  have link := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right pCap Rat.natCast_nonneg)
    (path_thin_link_charge τ0 factor0 Llarge vL)
  have t : τ/16≤h/2 := by grind only
  have u := Rat.mul_le_mul_of_nonneg_left t (Rat.natCast_nonneg (a:=v))
  calc
    _ ≤ (h/2)*(v:Rat)+(v:Rat)*(h/2) :=
      rat_add_le (by rw [←Rat.mul_assoc];exact duty) (Rat.le_trans link u)
    _ = (v:Rat)*h := by
      rw [Rat.mul_comm (h/2) (v:Rat),←Rat.mul_add]
      congr 1
      simp only [Rat.div_def]
      grind only
end BHPT.AtomPrep.Parity
