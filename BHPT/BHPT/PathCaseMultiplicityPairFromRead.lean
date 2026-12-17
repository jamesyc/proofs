module
public import BHPT.PathCaseMultiplicityNativeDirected
public import BHPT.PathCaseMultiplicityUnordered

@[expose] public section

/-! Group the two orientations of every original crop in the same
completed native receipt. Owners and coordinates are the geometry
interface, never fresh probability parameters. -/
namespace BHPT.PathCase.StageG
open Coins Nibble Binary AtomPrep PinMerge AtomPrep.Parity CPanel
variable {b m j c : Nat} {F : Family m} {B : (i : Fin m)→BarePacking (F i)} {C : Plans B}
variable {Fatom : Fin j→AtomTemplate (hostOrder b) m} {Paint : BulkPaint (hostOrder b) m c}
    (Menu : BulkProgram Fatom Paint) (st : BulkStatus (hostOrder b) m) (σ : BulkTape (hostOrder b) m c)
variable {n J Br N K : Nat} {ι : Type}
    {Rows : List (TrackedRow n (Menu.live st σ).length)} {Ls : List ι}
    {T : ι→ProductTest n (Menu.live st σ).length} {U : ι→List (Fin n)} {s lam r u t rb tb : Rat}
    {PG : Hypergraph n (Menu.live st σ).length}
variable {V : List (AtomChoice Fatom)} {Cap rank : Nat} {p q : Rat}
local notation "Hst" => (History PG)
variable (owner : Tip C→Fin j) (position : ∀ a : Tip C,Fin (Fatom (owner a)).free)

theorem unordered_from_paid {k : Nat}
    (A : CalibratedHistorySpec PG J Br N K Rows Ls T U s lam r u t rb tb)
    (Rsv : ReserveFactory (G:=PG) V Cap rank p q)
    (rate : Rat) (rate0 : 0≤rate) (p0 : 0≤p) (halfp : 2*p≤rate)
    (X : List (Ticket C)) (len : X.length=k)
    (x y : Fin (hostOrder b)) (ne : x≠y)
    (E : (Σ z : List Hst,List (BackupSnapshot V (Rsv.unpaid z) Cap))→Exterior C b) (success : (Σ z : List Hst,List (BackupSnapshot V (Rsv.unpaid z) Cap))→Bool)
    (nonneg : ∀ z∈Rsv.experiment A (initial PG,[]),0≤z.2)
    (apart : (∀ a∈X,∀ d∈X,a.1=d.1→a=d) →
      ∀ (i j : Fin (2*k)),owner (endpointAt X len i)=owner (endpointAt X len j)→i=j)
    (book_ready : (∀ a∈X,∀ d∈X,a.1=d.1→a=d) → ∀ orient∈labelTuples 2 k,∀ ol : orient.length=k,
      ∃ book : A.DemandBook (2*k) rate,∀ (i : Fin (2*k)), @Eq (List (Fin (Menu.live st σ).length))
      (@CalibratedHistorySpec.DemandBook.coordinates n (Menu.live st σ).length PG ι J Br N K Rows Ls T U s lam r u t rb tb A (2*k) rate book i)
      (@BulkProgram.endpointCandidates (hostOrder b) m j c Fatom Paint Menu st σ
        (owner (endpointAt X len i)) (position (endpointAt X len i)) (endpointLabel x y orient ol i)))
    (read : ∀ (Z : List Hst×Rat) (Y : List (BackupSnapshot V (Rsv.unpaid Z.1) Cap)×Rat),
      Z∈histories (A.steps.map BoundedStep.trial) (initial PG,[]) →
      Y∈histories (((Rsv.plan Z.1).steps (fun _=>none)).map BoundedStep.trial) (Rsv.start Z.1) →
      success ⟨Z.1,Y.1⟩=true →
      ∃ (z : Hst) (u : BackupSnapshot V (Rsv.unpaid Z.1) Cap) (O : State (atomChoiceHypergraph (Menu.live st σ))) (P : BulkReceipt (Menu.live st σ) V O Cap),
        Z.1.getLast?=some z ∧ Y.1.getLast?=some u ∧
        @State.matching _ (Menu.live st σ).length (atomChoiceHypergraph (Menu.live st σ)) O = @State.matching n (Menu.live st σ).length PG z.1 ∧
        passes (A.steps.map BoundedStep.guard) Z.1=true ∧
        P.repair.paid=u.paid.paid ∧ ∀ a : Tip C,
        (E ⟨Z.1,Y.1⟩).image (site C a).1 (site C a).2=(P.paid.pick (owner a)).atFree (position a)) :
    weightedEvent (Rsv.experiment A (initial PG,[]))
      (fun z=>success z && X.all (actualPairHit (E z) x y))≤(2*(((J+1:Nat):Rat)*rate)^2)^k := by
  classical
  by_cases g : ∃ a∈X,∃ d∈X,a≠d ∧ a.1=d.1
  · have f : (fun z : (Σ z : List Hst,List (BackupSnapshot V (Rsv.unpaid z) Cap))=>success z && X.all (actualPairHit (E z) x y))=(fun _=>false) := by
      funext z
      rw [repeated_guest_cannot_hit (E z) x y ne X g,Bool.and_false]
    rw [f]
    unfold weightedEvent
    simp only [indicator,Bool.false_eq_true,ite_false,Rat.mul_zero,rat_sum_const]
    exact Rat.pow_nonneg (Rat.mul_nonneg (by decide) (Rat.pow_nonneg
      (Rat.mul_nonneg Rat.natCast_nonneg rate0)))
  have guests (a : Ticket C) (aX : a∈X) (d : Ticket C) (dX : d∈X) (row : a.1=d.1) :
      a=d := Classical.byContradiction (fun n=>g ⟨a,aX,d,dX,n,row⟩)
  refine unordered_from_real_directed _ nonneg E x y ne X len success (((J+1:Nat):Rat)*rate) ?_
  intro orient inside ol
  obtain ⟨book,exactMatches⟩ := book_ready guests orient inside ol
  refine @BulkProgram.actual_native_directed (hostOrder b) m j c Fatom Paint Menu st σ n J Br N K ι
    Rows Ls T U s lam r u t rb tb PG A V Cap rank p q Rsv (2*k)
    (fun i=>owner (endpointAt X len i)) (apart guests)
    (fun i=>position (endpointAt X len i)) (endpointLabel x y orient ol)
    rate rate0 p0 halfp book exactMatches _ ?_
  intro Z Y hz hY all
  have okz := (Bool.and_eq_true_iff.mp all).1
  obtain ⟨z,u,O,P,zl,ul,owners,pass,eq,actual⟩ := read Z Y hz hY okz
  refine ⟨z,u,O,P,zl,ul,owners,pass,eq,?_⟩
  intro i
  have oriented := (Bool.and_eq_true_iff.mp all).2
  unfold completeOrientedHit at oriented
  have h := List.all_eq_true.mp oriented i (List.mem_finRange _)
  exact (actual (endpointAt X len i)).symm.trans (of_decide_eq_true h)

end BHPT.PathCase.StageG
