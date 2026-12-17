module
public import BHPT.PathCaseMultiplicityDemandBook
public import BHPT.PathCaseMultiplicityPhysical
public import BHPT.PathCaseMultiplicityMixedCover
public import BHPT.PathCaseMultiplicityPadded

@[expose] public section

/-! Concrete directed bound from the paid physical slot readout.
The demand book uses the native positive coordinates. The source
ordinary state and its measured chronology have the same public
matching, even when the latter was privately rank padded. -/
namespace BHPT.AtomPrep.PinMerge.BulkProgram
open Coins Nibble Binary PathCase
variable {v g j c : Nat} {F : Fin j→AtomTemplate v g} {P : BulkPaint v g c}
    (A : BulkProgram F P) (st : BulkStatus v g) (σ : BulkTape v g c)
variable {n J Br N K : Nat} {ι : Type}
    {Rows : List (TrackedRow n (A.live st σ).length)}
    {L : List ι}
    {T : ι→ProductTest n (A.live st σ).length}
    {U : ι→List (Fin n)}
    {s lam r u t rb tb : Rat}
    {G : Hypergraph n (A.live st σ).length}
    (C : CalibratedHistorySpec G J Br N K Rows L T U s lam r u t rb tb)
variable {V : List (AtomChoice F)} {Cap rank : Nat} {p q : Rat} (Rsv : ReserveFactory (G:=G) V Cap rank p q)

theorem actual_native_directed {k : Nat}
    (a : Fin k→Fin j) (distinct : ∀ i j,a i=a j→i=j)
    (x : ∀ i,Fin (F (a i)).free) (y : Fin k→Fin v)
    (rate : Rat) (rate0 : 0≤rate) (p0 : 0≤p) (halfp : 2*p≤rate)
    (book : C.DemandBook k rate)
    (rows : ∀ i,book.coordinates i=A.endpointCandidates st σ (a i) (x i) (y i))
    (hit : (Σ z : List (History G),List (BackupSnapshot V (Rsv.unpaid z) Cap))→Bool)
    (read : ∀ (Z : List (History G)×Rat) (Y : List (BackupSnapshot V (Rsv.unpaid Z.1) Cap)×Rat),
      Z∈histories (C.steps.map BoundedStep.trial) (initial G,[]) →
      Y∈histories (((Rsv.plan Z.1).steps (fun _=>none)).map BoundedStep.trial) (Rsv.start Z.1) →
      hit ⟨Z.1,Y.1⟩=true →
      ∃ (z : History G) (u : BackupSnapshot V (Rsv.unpaid Z.1) Cap)
        (O : State (atomChoiceHypergraph (A.live st σ))) (P : BulkReceipt (A.live st σ) V O Cap),
        Z.1.getLast?=some z ∧ Y.1.getLast?=some u ∧ O.matching=z.1.matching ∧
        passes (C.steps.map BoundedStep.guard) Z.1=true ∧ P.repair.paid=u.paid.paid ∧
        ∀ i,(P.paid.pick (a i)).atFree (x i)=y i) :
    weightedEvent (Rsv.experiment C (initial G,[])) hit≤(((J+1:Nat):Rat)*rate)^k := by
  apply directed_hit_cap C Rsv rate0 p0 halfp book a distinct y hit
  intro Z Y zMem yMem h
  obtain ⟨z,u,O,P,zl,ul,owners,ok,eq,hit⟩ := read Z Y zMem yMem h
  refine ⟨z,u,zl,ul,ok,?_⟩
  intro i
  obtain h|h := A.actual_endpoint_source st σ V O Cap P (a i) (x i) (y i) (hit i)
  · obtain ⟨e,mem,placed⟩ := h
    exact .inl ⟨e,owners ▸ mem,(rows i).symm ▸ placed⟩
  · rw [eq] at h
    exact .inr h

end BHPT.AtomPrep.PinMerge.BulkProgram
