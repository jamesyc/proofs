module
public import BHPT.GatePorts
public import BHPT.AtomDecompANprior

@[expose] public section
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun BulkSnapshot PinColor
variable {v g K c r : Nat} {F : Family g} {U : AtomDecomposition F K} (X : U.Scaffold v)
    (Q : BulkGround (rosterHome X.hub) r) (I : BulkInk c) (P : NativeAnchorPaint v g c)
    (y z : Fin v)

variable {B : BulkPaint v g c} {a C s ρ : Rat} {ink : Fin c}
    (J : BulkSnapshot B P ink s C a)
    (supply : InkSupply B I Q ρ) (pos : 0<ρ)

private theorem gain_at {u x : Rat} (u0 : 0<u) (l : u≤x) :
    0<x ∧ 0≤x⁻¹ ∧ x⁻¹≤u⁻¹ := by
  have x0 : 0<x := by grind
  refine ⟨x0,Rat.le_of_lt (Rat.inv_pos.mpr x0),?_⟩
  apply Rat.le_of_mul_le_mul_right _ x0
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt x0)]
  have p := Rat.mul_le_mul_of_nonneg_left l (Rat.le_of_lt (Rat.inv_pos.mpr u0))
  rwa [Rat.inv_mul_cancel _ (Rat.ne_of_gt u0)] at p

include J supply pos in
theorem gate_density (b : Bool) (i : Fin U.nonhubSites.length)
    (t : BulkColor v g c) (m : t∈X.gatePorts Q I P y z b i) :
    0<B.density t ∧ Box (B.density t)⁻¹ (C+ρ⁻¹) := by
  have cap := J.rate.cap
  have c1 := J.rate.one
  have r0 := Rat.inv_pos.mpr pos
  unfold gatePorts at m
  split at m
  · rename_i on
    simp only [List.mem_cons] at m
    rcases m with rfl|rfl|m
    · rw [J.density]
      have l := gain_at J.rate.positive (J.rate.slot _ _ on.1)
      unfold Box
      grind
    · have l := gain_at pos (supply.fresh _ _ (on.2.1.1 y (by simp)) _ (.inl rfl))
      unfold Box
      grind
    cases b with
    | false => simp at m
    | true =>
      simp only [ite_true,List.mem_singleton] at m
      subst t
      rw [J.density]
      have o := on.2.2
      rw [NativeAnchorPaint.queryEdge,dite_eq_left (X.gate_ne Q P y z on)] at o
      have l := gain_at J.rate.positive (J.rate.direct _ o)
      unfold Box
      grind
  · exact False.elim (List.not_mem_nil m)

include J supply pos in
theorem gate_gain (b : Bool) (i : Fin U.nonhubSites.length) :
    Box (BulkGauge.gain B (X.gatePorts Q I P y z b i)) ((C+ρ⁻¹)^3) := by
  have h : 1≤C+ρ⁻¹ := by have m := J.rate.one;have q := Rat.inv_pos.mpr pos;grind
  exact (BulkGauge.norm B _ (fun t m=>(X.gate_density Q I P y z J supply pos b i t m).2)).weaken
    (Spur.pow_mono h (X.gate_width Q I P y z b i))

end BHPT.AtomPrep.AtomDecomposition.Scaffold
