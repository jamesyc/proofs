module
public import BHPT.PathCaseMultiplicityCropBook
public import BHPT.PathCaseMultiplicityRateBook

@[expose] public section

/-! The original sorted P2/P3 endpoint chart, with one shared
price chosen before the orientation word is ever specified. -/
namespace BHPT.AtomPrep.Parity.Program
open Coins Nibble Binary Decomp PathCase StageG PinMerge
variable {g K w l b k c : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l (hostOrder b)) {J₀ : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans J₀) (high : 2≤baseCut w K (hostOrder b)) (ok : ∀ i,(S.plans i).Allowed (C i))
    (I : S.D.Installed (hostOrder b))
    {R : (S.trim C high ok).body.Expansion} (clean : R.clean (S.flagged C high ok))
    (B : BulkBoard R (hostOrder b) c)

include I in
theorem original_chart_book
    (v0 : 0<hostOrder b)
    (live : B.Current (S.pathChanges C high ok clean B))
    (loose : ∀ a,(B.cell a).Loose (S.pathChanges C high ok clean B a))
    {n J Br N power : Nat} {ι : Type}
    {Rows : List (TrackedRow n ((B.policyAt (S.pathChanges C high ok clean B) false).live B.status B.tape).length)}
    {Ls : List ι}
    {T : ι→ProductTest n ((B.policyAt (S.pathChanges C high ok clean B) false).live B.status B.tape).length}
    {U : ι→List (Fin n)} {s lam r u t rb tb : Rat}
    {PG : Hypergraph n ((B.policyAt (S.pathChanges C high ok clean B) false).live B.status B.tape).length}
    (A : CalibratedHistorySpec PG J Br N power Rows Ls T U s lam r u t rb tb)
    (same : A.weight=(B.policyAt (S.pathChanges C high ok clean B) false).normalized B.status B.tape)
    (nn : ∀ e,0≤A.weight e)
    (lam0 : 0≤lam) (d rate : Rat) (d0 : 0≤d)
    (rel : ∀ j : Fin J,lam/residualTime s Br j.val≤d)
    (allow : d*((B.floor⁻¹+roleError K B.amp B.floor B.δ B.error B.ε B.μ)/(hostOrder b:Rat))≤rate)
    (X : List (Ticket C)) (len : X.length=k) (nd : X.Nodup)
    (guests : ∀ a∈X,∀ d∈X,a.1=d.1→a=d)
    (x y : Fin (hostOrder b)) (orient : List (Fin 2)) (ol : orient.length=k) :
    ∃ book : A.DemandBook (2*k) rate,∀ (i : Fin (2*k)),
      book.coordinates i=(B.policyAt (S.pathChanges C high ok clean B) false).endpointCandidates B.status B.tape
        (S.orientedOwner C high ok X len i) (S.orientedCoordinate C high ok B X len i) (endpointLabel x y orient ol i) := by
  let M := S.pathChanges C high ok clean B
  let own := S.orientedOwner C high ok X len
  let pos := S.orientedCoordinate C high ok B X len
  let lab := endpointLabel x y orient ol
  have distinct : ∀ i j,own i=own j→i=j := S.every_chart_atom_distinct C high ok I X len nd guests
  let book := B.original_endpoint_book M A v0 live loose own distinct pos lab
    (fun i=>S.endpoint_is_original_mark C high ok clean B (endpointAt X len i))
    same (by rw [←same]; exact nn) lam0 d rate d0 rel allow
  exact ⟨book,fun _=>rfl⟩

end BHPT.AtomPrep.Parity.Program
