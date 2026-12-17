module
public import BHPT.PathCaseMultiplicityCaps
public import BHPT.PathCaseMultiplicityOrdinaryDates

@[expose] public section

/-! The rate book for the chronological query consists of original
marked ordinary candidate indices and their already-calibrated row
and column symbol prices. No independent candidate law is supplied. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern Decomp PathCase
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c) (M : B.Changes)
variable {n J Br N K₀ : Nat} {ι : Type} {Rows : List (TrackedRow n ((B.policyAt M false).live B.status B.tape).length)}
  {Ls : List ι} {T : ι→ProductTest n ((B.policyAt M false).live B.status B.tape).length}
  {U : ι→List (Fin n)} {s lam r u t rb tb : Rat}
  {G : Hypergraph n ((B.policyAt M false).live B.status B.tape).length}
  (C : CalibratedHistorySpec G J Br N K₀ Rows Ls T U s lam r u t rb tb)

noncomputable def original_endpoint_book {k : Nat}
    (v0 : 0<v) (live : B.Current M) (loose : ∀ a,(B.cell a).Loose (M a))
    (a : Fin k→Fin D.jobs.length) (distinct : ∀ i j,a i=a j→i=j)
    (x : ∀ i,Fin (B.job (a i)).free) (y : Fin k→Fin v)
    (marked : ∀ i,B.tagged M (a i) (x i)=true)
    (same : C.weight=(B.policyAt M false).normalized B.status B.tape)
    (nn : ∀ e,0≤(B.policyAt M false).normalized B.status B.tape e)
    (lam0 : 0≤lam) (d rate : Rat) (d0 : 0≤d)
    (rel : ∀ j : Fin J,lam/residualTime s Br j.val≤d)
    (allow : d*((B.floor⁻¹+roleError K B.amp B.floor B.δ B.error B.ε B.μ)/(v:Rat))≤rate) :
    C.DemandBook k rate where
  coordinates i := (B.policyAt M false).endpointCandidates B.status B.tape (a i) (x i) (y i)
  disjoint i j ne := (B.policyAt M false).endpoint_candidates_disjoint B.status B.tape
    (fun eq=>ne (distinct i j eq)) (x i) (x j) (y i) (y j)
  load day h i := by
    let A := (B.policyAt M false).endpointCandidates B.status B.tape (a i) (x i) (y i)
    have patch := C.proposal_cap day h A lam0 d d0 (rel day) (by simpa only [same] using nn)
    rw [same] at patch
    exact Rat.le_trans patch (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
      (B.marked_candidate_mass M v0 live loose (a i) (x i) (y i) (marked i)) d0) allow)

end BHPT.AtomPrep.PinMerge.BulkBoard
