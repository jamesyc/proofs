module
public import BHPT.PhysicalPlainGate

@[expose] public section
/-! Unweighted gate test on the nonhub skeleton. The address pair
is separated by the guest/target exclusion and the original skeleton
chronology; coincident host endpoints are screened beforehand. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun BulkSnapshot PinColor
variable {v g K c : Nat} {F : Family g} {U : AtomDecomposition F K} (X : U.Scaffold v)
    (P : NativeAnchorPaint v g c) (z : Fin v)

def spineOn (i : Fin U.nonhubSites.length) : Prop :=
  P.staticSlot (X.skelPair i).1 z=true ∧ P.queryEdge z (X.skelPair i).2=true

theorem spine_ne {i : Fin U.nonhubSites.length} (on : X.spineOn P z i) :
    z≠(X.skelPair i).2 := by
  intro e
  have a := on.2
  simp [NativeAnchorPaint.queryEdge,e] at a

open scoped Classical in
noncomputable def spinePorts (b : Bool) (i : Fin U.nonhubSites.length) :
    List (BulkColor v g c) :=
  if h : X.spineOn P z i then
    (guestSlotPort (X.skelPair i).1 z,P.slotColor)::
        (if b then [(physicalPort (Edge.ofDistinct z (X.skelPair i).2
          (X.spine_ne P z h)),P.directColor)] else [])
  else []

theorem spine_width (b : Bool) (i : Fin U.nonhubSites.length) :
    (X.spinePorts P z b i).length≤3 := by
  unfold spinePorts
  split <;> cases b <;> simp

theorem spine_hit (b : Bool) : BulkColumn.HitBound X.gateWidth
    (fun i=>BulkGauge.wires (X.spinePorts P z b i)) := by
  intro L nd Y use
  apply X.gate_coverage L nd Y
  intro i hi
  obtain ⟨w,m,k,l⟩ := use i hi
  dsimp only [spinePorts] at m
  split at m
  · rename_i on
    simp only [BulkGauge.wires,List.map_cons,List.mem_cons] at m
    rcases m with rfl|m
    · rw [BulkGauge.slot] at k; exact .inl k
    cases b with
    | false => simp at m
    | true =>
      simp only [ite_true,List.map_cons,List.map_nil,List.mem_singleton] at m
      subst w
      rcases BulkGauge.edge z _ (X.spine_ne P z on) P.directColor with h|h
      · rw [h] at k; exact .inr k
      · rw [h] at l; exact .inr l
  · exact False.elim (List.not_mem_nil m)

theorem spine_far (d : Nat) (sk : d≤X.bound.radius)
    (slot : ∀ i,P.staticSlot i z=true →
      ¬Within (hubIncidence (rosterHome X.hub)) d (.inr i) (.inl z))
    (b : Bool) (i : Fin U.nonhubSites.length) :
    BulkGauge.clean (X.spinePorts P z b i) (rosterHome X.hub) d := by
  unfold spinePorts BulkGauge.clean
  split
  · rename_i on
    have avoid := slot _ on.1
    have fixed : ¬Within (hubIncidence (rosterHome X.hub)) d
        (.inr (X.skelPair i).1) (.inl (X.skelPair i).2) :=
      fun h=>X.skelpair_far i (radius_widen sk h)
    cases b
    · exact List.pairwise_singleton ..
    refine List.pairwise_cons.mpr ⟨?_,List.pairwise_singleton ..⟩
    intro x h
    rw [List.mem_singleton.mp h]
    unfold BulkWire.Separated PairWithin
    rw [BulkGauge.slot]
    rcases BulkGauge.edge z _ (X.spine_ne P z on) P.directColor with h|h <;> rw [h] <;> rintro (q|q)
    · exact fixed q.1
    · exact avoid q.1
    · exact avoid q.1
    · exact fixed q.1
  exact List.Pairwise.nil

variable {B : BulkPaint v g c} {a C s : Rat} {ink : Fin c}
    (J : BulkSnapshot B P ink s C a)

private theorem invsmall {x : Rat} (u : 0<a) (l : a≤x) (m : a⁻¹≤C) :
    0<x ∧ Box x⁻¹ C := by
  have pos : 0<x := by grind
  have h : x⁻¹≤a⁻¹ := by
    apply Rat.le_of_mul_le_mul_right _ pos
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt pos)]
    have z := Rat.mul_le_mul_of_nonneg_left l (Rat.le_of_lt (Rat.inv_pos.mpr u))
    rwa [Rat.inv_mul_cancel _ (Rat.ne_of_gt u)] at z
  unfold Box
  have p := Rat.inv_pos.mpr pos
  grind

include J in
theorem spine_density (b : Bool) (i : Fin U.nonhubSites.length)
    (t : BulkColor v g c) (m : t∈X.spinePorts P z b i) :
    0<B.density t ∧ Box (B.density t)⁻¹ C := by
  unfold spinePorts at m
  split at m
  · rename_i on
    rcases List.mem_cons.mp m with rfl|m
    · rw [J.density]
      exact invsmall J.rate.positive (J.rate.slot _ _ on.1) J.rate.cap
    cases b with
    | false => simp at m
    | true =>
      rw [List.mem_singleton.mp m,J.density]
      have o := on.2
      rw [NativeAnchorPaint.queryEdge,dite_eq_left (X.spine_ne P z on)] at o
      exact invsmall J.rate.positive (J.rate.direct _ o) J.rate.cap
  · exact False.elim (List.not_mem_nil m)

include J in
theorem spine_gain (b : Bool) (i : Fin U.nonhubSites.length) :
    Box (BulkGauge.gain B (X.spinePorts P z b i)) (C^3) :=
  (BulkGauge.norm B _ (fun t m=>(X.spine_density P z J b i t m).2)).weaken
    (Spur.pow_mono J.rate.one (X.spine_width P z b i))

end BHPT.AtomPrep.AtomDecomposition.Scaffold
