module
public import BHPT.GateCoverage

@[expose] public section
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun BulkSnapshot PinColor
variable {v g K c r : Nat} {F : Family g} {U : AtomDecomposition F K} (X : U.Scaffold v)
    (Q : BulkGround (rosterHome X.hub) r) (I : BulkInk c) (P : NativeAnchorPaint v g c)
    (y z : Fin v)

def gateOn (i : Fin U.nonhubSites.length) : Prop :=
  P.staticSlot (X.skelPair i).1 z=true ∧ Q.common (X.skelPair i).1 [y] ∧
    P.queryEdge z (X.skelPair i).2=true

theorem gate_ne {i : Fin U.nonhubSites.length} (on : X.gateOn Q P y z i) :
    z≠(X.skelPair i).2 := by
  intro e
  have a := on.2.2
  simp [NativeAnchorPaint.queryEdge,e] at a

open scoped Classical in
noncomputable def gatePorts (b : Bool) (i : Fin U.nonhubSites.length) :
    List (BulkColor v g c) :=
  if h : X.gateOn Q P y z i then
    (guestSlotPort (X.skelPair i).1 z,P.slotColor)::
      (guestSlotPort (X.skelPair i).1 y,I.ordinarySlot)::
        (if b then [(physicalPort (Edge.ofDistinct z (X.skelPair i).2
          (X.gate_ne Q P y z h)),P.directColor)] else [])
  else []

theorem gate_width (b : Bool) (i : Fin U.nonhubSites.length) :
    (X.gatePorts Q I P y z b i).length≤3 := by
  unfold gatePorts
  split <;> cases b <;> simp

theorem gate_hit (b : Bool) : BulkColumn.HitBound X.gateWidth
    (fun i=>BulkGauge.wires (X.gatePorts Q I P y z b i)) := by
  intro L nd Y use
  apply X.gate_coverage L nd Y
  intro i hi
  obtain ⟨w,m,k,l⟩ := use i hi
  dsimp only [gatePorts] at m
  split at m
  · rename_i on
    simp only [BulkGauge.wires,List.map_cons,List.mem_cons] at m
    rcases m with rfl|rfl|m
    · rw [BulkGauge.slot] at k; exact .inl k
    · rw [BulkGauge.slot] at k; exact .inl k
    cases b with
    | false => simp at m
    | true =>
      simp only [ite_true,List.map_cons,List.map_nil,List.mem_singleton] at m
      subst w
      rcases BulkGauge.edge z _ (X.gate_ne Q P y z on) P.directColor with h|h
      · rw [h] at k; exact .inr k
      · rw [h] at l; exact .inr l
  · exact False.elim (List.not_mem_nil m)

private theorem safe_pair {H : Fin g→Fin v→Prop} {d : Nat} (i : Fin g)
    (z p t : Fin v) (a b : Fin c) (d₀ : z≠p)
    (avoid : ¬Within (hubIncidence H) d (.inr i) (.inl z))
    (fixed : ¬Within (hubIncidence H) d (.inr i) (.inl p)) :
    BulkWire.Separated H d (.color (guestSlotPort i t) b)
      (.color (physicalPort (Edge.ofDistinct z p d₀)) a) := by
  unfold BulkWire.Separated PairWithin
  rw [BulkGauge.slot]
  rcases BulkGauge.edge z p d₀ a with e|e <;> rw [e] <;> rintro (h|h)
  · exact fixed h.1
  · exact avoid h.1
  · exact avoid h.1
  · exact fixed h.1

theorem gate_far (d : Nat) (sk : d≤X.bound.radius) (reach : d≤r)
    (far : ¬Within (hubIncidence (rosterHome X.hub)) d (.inl z) (.inl y))
    (slot : ∀ i,P.staticSlot i z=true →
      ¬Within (hubIncidence (rosterHome X.hub)) d (.inr i) (.inl z))
    (b : Bool) (i : Fin U.nonhubSites.length) :
    BulkGauge.clean (X.gatePorts Q I P y z b i) (rosterHome X.hub) d := by
  unfold gatePorts BulkGauge.clean
  split
  · rename_i on
    have avoid := slot _ on.1
    have fixed : ¬Within (hubIncidence (rosterHome X.hub)) d
        (.inr (X.skelPair i).1) (.inl (X.skelPair i).2) :=
      fun h=>X.skelpair_far i (radius_widen sk h)
    have pair : BulkWire.Separated (rosterHome X.hub) d
        (.color (guestSlotPort (X.skelPair i).1 z) P.slotColor)
        (.color (guestSlotPort (X.skelPair i).1 y) I.ordinarySlot) := by
      unfold BulkWire.Separated PairWithin
      rw [BulkGauge.slot,BulkGauge.slot]
      rintro (h|h)
      · exact far h.2
      · exact on.2.1.1 y (by simp) (Q.inside _ _ (radius_widen reach h.1))
    cases b
    · exact List.pairwise_cons.mpr ⟨fun x m=>(List.mem_singleton.mp m).symm ▸ pair,
        List.pairwise_singleton ..⟩
    apply List.pairwise_cons.mpr
    refine ⟨?_,List.pairwise_cons.mpr ⟨?_,List.pairwise_singleton ..⟩⟩
    · intro x m
      simp only [ite_true,List.map_cons,List.map_nil,List.mem_cons,
        List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact pair
      exact safe_pair _ _ _ _ _ _ _ avoid fixed
    · intro x m
      rw [List.mem_singleton.mp m]
      exact safe_pair _ _ _ _ _ _ _ avoid fixed
  exact List.Pairwise.nil

end BHPT.AtomPrep.AtomDecomposition.Scaffold
