module
public import BHPT.PinUniformStock
public import BHPT.TerminalTransfer

@[expose] public section

namespace BHPT.AtomPrep.PinSample

open Coins Nibble TerminalMoments
variable {β : Type}

/-- Replacing an empirical pin denominator by its frozen reference
does not average errors against the number of hubs. It pays the
actual signed numerator's chosen absolute majorant. -/
theorem denominator_replacement (d W a A e : Rat) (d0 : 0<d)
    (e0 : 0≤e) (e1 : e≤1/2)
    (size : Box (W-d) (e*d)) (numerator : Box a A) :
    0<W ∧ Box (a/W-a/d) (2*e*(A/d)) := by
  have a0 : 0≤A := by have h := numerator.1; have k := numerator.2; grind
  have lower : d/2≤W := by
    have q := Rat.mul_le_mul_of_nonneg_right e1 (Rat.le_of_lt d0)
    have s := size.1
    grind
  have half : 0<d/2 := Rat.mul_pos d0 (Rat.inv_pos.mpr (by decide))
  have W0 : 0<W := by grind
  have Wi := Rat.le_of_lt (Rat.inv_pos.mpr W0)
  have di := Rat.le_of_lt (Rat.inv_pos.mpr d0)
  have dz : Box (d-W) (e*d) := by
    have e' : d-W=-(W-d) := by grind
    exact e' ▸ size.neg
  have b := dz.mul (show Box W⁻¹ W⁻¹ from ⟨by grind,Rat.le_refl⟩)
  have r : (e*d)*W⁻¹≤2*e := by
    have t := Rat.mul_le_mul_of_nonneg_left lower (show (0:Rat)≤2*e by grind)
    have u : e*d≤2*e*W := by grind
    have p := Rat.mul_le_mul_of_nonneg_right u Wi
    rw [Rat.mul_assoc (2*e) W W⁻¹,Rat.mul_inv_cancel W (Rat.ne_of_gt W0),Rat.mul_one] at p
    exact p
  have measured : Box ((d-W)*W⁻¹) (2*e) := ⟨by have h := b.1; grind,Rat.le_trans b.2 r⟩
  have ad := numerator.mul (show Box d⁻¹ d⁻¹ from ⟨by grind,Rat.le_refl⟩)
  have eq : a/W-a/d=((d-W)*W⁻¹)*(a*d⁻¹) := by
    have g := Rat.mul_inv_cancel W (Rat.ne_of_gt W0)
    have h := Rat.mul_inv_cancel d (Rat.ne_of_gt d0)
    simp only [Rat.div_def]
    grind
  refine ⟨W0,?_⟩
  rw [eq,Rat.div_def]
  exact measured.mul ad

theorem all_denominators_replacement (H : List β) (d W a A : β→Rat)
    (e : Rat) (e0 : 0≤e) (e1 : e≤1/2)
    (d0 : ∀ u∈H,0<d u) (sizes : ∀ u∈H,Box (W u-d u) (e*d u))
    (numerators : ∀ u∈H,Box (a u) (A u)) :
    Box (((H.map fun u => a u/W u).sum)-((H.map fun u => a u/d u).sum))
      (2*e*((H.map fun u => A u/d u).sum)) := by
  rw [←rat_sum_map_sub,←rat_sum_map_scale]
  exact sum_box H _ _ (fun u hu => (denominator_replacement (d u) (W u) (a u) (A u) e
    (d0 u hu) e0 e1 (sizes u hu) (numerators u hu)).2)

variable {α : Type} [DecidableEq α]

/-- Pointwise denominator transfer for the genuine uniform injection,
including unbounded concentration of signed coefficients on a
single hub. -/
theorem uniform_pin_observable_replacement (S : List α) (n j : Nat) (nd : S.Nodup)
    (fit : n≤S.length) (jN : j<n) (f : α→Rat)
    (d A e : Rat) (d0 : 0<d) (e0 : 0≤e) (e1 : e≤1/2)
    (size : Box ((S.length:Rat)-d) (e*d)) (bound : Box ((S.map f).sum) A) :
    Box (takeMean S n (valueAt j f)-((S.map f).sum)/d) (2*e*(A/d)) := by
  rw [uniform_slot_observable S n j nd fit jN f]
  exact (denominator_replacement d (S.length:Rat) ((S.map f).sum) A e d0 e0 e1 size bound).2

end BHPT.AtomPrep.PinSample
