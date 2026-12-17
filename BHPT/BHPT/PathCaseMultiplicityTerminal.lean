module
public import BHPT.PathCaseMultiplicityPaidScore
public import BHPT.PathCaseMultiplicityPadded

@[expose] public section

/-! The actual tests, not just frozen-reference scores, hold on every
admitted chronology. This is what permits constructing its own real
native reserve shelf from its uncovered jobs. -/
namespace BHPT.PathCase.CalibratedHistorySpec
open Coins Nibble Binary
variable {v m : Nat} {G : Hypergraph v m} {ι : Type}
variable {J B N K : Nat} {Rows : List (TrackedRow v m)} {L : List ι}
    {T : ι→ProductTest v m} {U : ι→List (Fin v)} {s lam r u t rb tb : Rat}
    (C : CalibratedHistorySpec G J B N K Rows L T U s lam r u t rb tb)

theorem terminal_original_test (u0 : 0≤u) (n : Nat) (M : Rat) (M1 : 1≤M)
    (z : List (History G)×Rat) (hz : z∈histories (C.steps.map BoundedStep.trial) (initial G,[]))
    (ok : passes (C.steps.map BoundedStep.guard) z.1=true)
    (y : History G) (last : z.1.getLast?=some y)
    (g : ι) (hg : g∈L)
    (shape : ∀ t∈T g,t.length≤B)
    (boxed : ∀ t∈T g,∀ f∈t,f.Boxed M)
    (cover : ∀ t∈T g,∀ f∈t,f.site∈U g)
    (degree : ∀ x∈U g,count (T g) (fun t=>hasSite t x)≤n) :
    Box (actualTest y.1 (T g)-referenceTest (T g))
      ((J:Rat)*(t+tb)+2*M^B*(n:Rat)*(s^J*(U g).length+(J:Rat)*u)) := by
  obtain ⟨live,cost⟩ := C.stock_history_score u0 z hz ok y last g hg
  have hm := terminal_test_error y.1 (T g) (U g) B n M M1 shape boxed cover degree
  let W := 2*M^B*(n:Rat)
  have wp : 0≤W := Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.pow_nonneg (by grind))) Rat.natCast_nonneg
  have cap := Rat.mul_le_mul_of_nonneg_left live wp
  have h := (hm.weaken cap).add cost
  have e : (actualTest y.1 (T g)-referenceTest (freezeTest y.1 (T g)))+
    (referenceTest (freezeTest y.1 (T g))-referenceTest (T g))=actualTest y.1 (T g)-referenceTest (T g) := by grind
  rw [e] at h
  change Box _ ((J:Rat)*(t+tb)+W*(s^J*((U g).length:Rat)+(J:Rat)*u))
  rwa [Rat.add_comm] at h

end BHPT.PathCase.CalibratedHistorySpec
