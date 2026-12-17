module
public import BHPT.AtomDecompWenergy

@[expose] public section

/-! The source row is a real structural charge before a pin draw.
The denominator is explicit: e.g. N in one guest, N² on a full
two-step predecessor comparison. -/
namespace BHPT.AtomPrep.AtomDecomposition
open Nibble Coins PinMerge PinSample.Meter
variable {g K v N base budget unit : Nat} {F : Family g} {U : AtomDecomposition F K}

structure RowPrice (U : AtomDecomposition F K) (w : ChargeRow F)
    (N unit base budget : Nat) : Prop where
  unit_pos : 0<unit
  off : U.offHubs w
  peak : ∀ i,∀ x∈(U i).anchors,w i x*N.log2^3≤base*unit
  sum : U.mass w≤budget*unit

def priceLimit (e base budget : Nat) (z C : Rat) :=
  signedCutoff e z (bill ((base:Rat)*C) ((budget:Rat)*C))

theorem divide_price {x k d t : Nat} (d0 : 0<d) (h : x*k≤t*d)
    {C : Rat} (c : 0≤C) :
    (x:Rat)*(C/(d:Rat))*(k:Rat)≤(t:Rat)*C := by
  have pos : 0<(d:Rat) := Rat.natCast_pos.mpr d0
  have mul := Rat.natCast_le_natCast.mpr h
  rw [Rat.natCast_mul,Rat.natCast_mul] at mul
  have large := Rat.mul_le_mul_of_nonneg_right mul c
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [show (x:Rat)*(C/(d:Rat))*(k:Rat)*(d:Rat) =
        (x:Rat)*(k:Rat)*((C/(d:Rat))*(d:Rat)) by grind,
    Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  grind

theorem ratio_nonneg {A : Rat} (h : 0≤A) {d : Nat} (d0 : 0<d) : 0≤A/(d:Rat) :=
  Rat.mul_nonneg h (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr d0)))

namespace Scaffold
variable (A : U.Scaffold v) {b : Coefficient F v} {w : ChargeRow F} {C : Rat}

theorem actual_width (d : Dominated b w C) (c : 0≤C) :
    (A.pricedPins d c).totalWidth=(A.hubSum w:Rat)*C := by
  rw [PinArray.totalWidth,hubSum,PinColor.cast_sum_nat,List.map_map,Rat.mul_comm,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  change _=C*(Series (A.pinRow w h):Rat)
  rw [Orientation.series_map,PinColor.cast_sum_nat,List.map_map,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun _ _ => Rat.mul_comm _ _

theorem actual_point (d : Dominated b w C) (c : 0≤C) {peak : Nat}
    (hc : ∀ i,∀ x∈(U i).anchors,w i x≤peak) :
    ∀ h j,(A.pricedPins d c).width h j≤(peak:Rat)*C := by
  intro h j
  have old := List.mem_append_right (U (A.pinSite h j).1).skeleton (A.pin_site_original h j)
  have a := hc (A.pinSite h j).1 (A.pinSite h j).2 (List.mem_append_left _ old)
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr a) c

theorem priced_safe {e : Nat} {z : Rat} (h : U.RowPrice w N unit base budget)
    (c : 0≤C) (z0 : 0<z) (d : Dominated b w (C/(unit:Rat)))
    (large : priceLimit e base budget z C≤N) :
    (A.pricedPins d (ratio_nonneg c h.unit_pos)).Safe (dyadicScale N e z z0) := by
  have cut : 0<(N.log2:Rat)^3 := Rat.pow_pos (Rat.natCast_pos.mpr
    (Nat.lt_of_lt_of_le (by decide : 0<16) (start_price _ _ _ large).1))
  let top := (base:Rat)*C/(N.log2:Rat)^3
  have bp := Rat.mul_nonneg (show 0≤(base:Rat) from Rat.natCast_nonneg) c
  have top0 : 0≤top := Rat.mul_nonneg bp (Rat.le_of_lt (Rat.inv_pos.mpr cut))
  apply PinArray.safe_dyadic (j:=(base:Rat)*C) (t:=(budget:Rat)*C) _ z0 top0 bp large
  · intro u i
    have old := List.mem_append_right (U (A.pinSite u i).1).skeleton (A.pin_site_original u i)
    have a := h.peak (A.pinSite u i).1 (A.pinSite u i).2 (List.mem_append_left _ old)
    have k := divide_price h.unit_pos a c
    rw [Rat.natCast_pow] at k
    apply Rat.le_of_mul_le_mul_right _ cut
    rw [show top*(N.log2:Rat)^3=(base:Rat)*C from Rat.div_mul_cancel (Rat.ne_of_gt cut)]
    exact k
  · rw [show top*(N.log2:Rat)^3=(base:Rat)*C from Rat.div_mul_cancel (Rat.ne_of_gt cut)]
    exact Rat.le_refl
  · rw [A.actual_width d (ratio_nonneg c h.unit_pos)]
    have m := h.sum
    rw [A.sources_split h.off] at m
    have ut : A.hubSum w*1≤budget*unit := by omega
    have upper := divide_price h.unit_pos ut c
    rwa [show ((1:Nat):Rat)=1 by rfl,Rat.mul_one] at upper

end Scaffold
end BHPT.AtomPrep.AtomDecomposition
