module
public import BHPT.AtomBulkFinishIncEnd
public import BHPT.AtomBulkFinishDoorPlain

@[expose] public section

/-! Enrol the complete host-degree family before choosing one ordinary
matching.  The resulting payment still satisfies every earlier watch. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition PinColor
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g → Nat}
variable (B : BulkBoard R v c) {C h n d b t : Nat} {u η e : Rat}

noncomputable def withDegrees (tests : List (BulkWatch B.job)) :=
  tests ++ (List.finRange v).map B.degreeWatch

theorem degree_mem (tests : List (BulkWatch B.job)) (y : Fin v) :
    B.degreeWatch y∈B.withDegrees tests :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange y))

theorem enroll_degrees (tests : List (BulkWatch B.job))
    (base : B.Ready B.noChanges C h n d b t u η tests)
    (order : 2≤v) (power : 1≤d) (rate : ((K+1:Nat):Rat)≤u)
    (size : bulkPaidCutoff K c (d+1) C h B.amp B.floor B.ε B.μ u η≤v) :
    B.Ready B.noChanges C h n (d+1) b t u η (B.withDegrees tests) := by
  refine { base with cutoff := size, meter := ?_, many := ?_ }
  · intro W m
    rcases List.mem_append.mp m with p|p
    · exact base.meter W p
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp p
    exact B.degree_tariff rate y
  · rw [withDegrees,List.length_append,List.length_map,List.length_finRange,Nat.pow_succ]
    have a : v≤v^d := by simpa using Nat.pow_le_pow_right base.pos power
    have q := Nat.mul_le_mul_left (v^d) order
    have h₀ := base.many
    omega

theorem Built.forget_degrees {B : BulkBoard R v c} {keep : NativePort v g → Bool}
    {tests : List (BulkWatch B.job)}
    (Q : B.Built B.noChanges keep (B.withDegrees tests) η) :
    ∃ P : B.Built B.noChanges keep tests η,P.paid=Q.paid := by
  exact ⟨{ Q with watch := fun W m => Q.watch W (List.mem_append_left _ m) }, rfl⟩

end BHPT.AtomPrep.PinMerge.BulkBoard
