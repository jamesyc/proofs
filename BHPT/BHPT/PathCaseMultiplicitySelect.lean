module
public import BHPT.PathCaseMultiplicityPairFromRead
public import BHPT.PathCaseMultiplicityRateBook
public import BHPT.PathCaseMultiplicityFinal

@[expose] public section

/-! Select exactly one successful native experiment outcome whose
original Stage B crop requests obey the endpoint multiplicity cap.
All probability obligations are discharged by the weighted law. -/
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
variable (owner : Tip C→Fin j) (position : ∀ a : Tip C,Fin (Fatom (owner a)).free)

theorem choose_native_all_tickets
    (A : CalibratedHistorySpec PG J Br N K Rows Ls T U s lam r u t rb tb)
    (Rsv : ReserveFactory (G:=PG) V Cap rank p q)
    (num : Rat) (num0 : 0≤num) (p0 : 0≤p) (half : 2*p≤num/(hostOrder b:Rat))
    (room : 2*J≤N) (large : stageBTailCut J num≤hostOrder b)
    (count : (tickets C).length≤(hostOrder b)^2) (v0 : 0<hostOrder b)
    (E : (Σ z : List (History PG),List (BackupSnapshot V (Rsv.unpaid z) Cap))→Exterior C b)
    (apart : ∀ X : List (Ticket C),∀ len : X.length=12,X.Nodup →
      (∀ a∈X,∀ d∈X,a.1=d.1→a=d) →
      ∀ (i j : Fin (2*12)),owner (endpointAt X len i)=owner (endpointAt X len j)→i=j)
    (book_ready : ∀ (x y : Fin (hostOrder b)) (X : List (Ticket C)),∀ len : X.length=12,X.Nodup →
      (∀ a∈X,∀ d∈X,a.1=d.1→a=d) → ∀ orient∈labelTuples 2 12,∀ ol : orient.length=12,
      ∃ book : A.DemandBook (2*12) (num/(hostOrder b:Rat)),∀ (i : Fin (2*12)),
      @Eq (List (Fin (Menu.live st σ).length))
        (@CalibratedHistorySpec.DemandBook.coordinates n (Menu.live st σ).length PG ι J Br N K Rows Ls T U s lam r u t rb tb A (2*12)
          (num/(hostOrder b:Rat)) book i)
        (Menu.endpointCandidates st σ (owner (endpointAt X len i))
          (position (endpointAt X len i)) (endpointLabel x y orient ol i)))
    (read : ∀ (Z : List (History PG)×Rat) (Y : List (BackupSnapshot V (Rsv.unpaid Z.1) Cap)×Rat),
      Z∈histories (A.steps.map BoundedStep.trial) (initial PG,[]) →
      Y∈histories (((Rsv.plan Z.1).steps (fun _=>none)).map BoundedStep.trial) (Rsv.start Z.1) →
      Rsv.success A ⟨Z.1,Y.1⟩=true →
      ∃ (z : History PG) (u : BackupSnapshot V (Rsv.unpaid Z.1) Cap)
        (O : State (atomChoiceHypergraph (Menu.live st σ))) (P : BulkReceipt (Menu.live st σ) V O Cap),
        Z.1.getLast?=some z ∧ Y.1.getLast?=some u ∧
        @State.matching _ (Menu.live st σ).length (atomChoiceHypergraph (Menu.live st σ)) O =
          @State.matching n (Menu.live st σ).length PG z.1 ∧
        passes (A.steps.map BoundedStep.guard) Z.1=true ∧
        P.repair.paid=u.paid.paid ∧ ∀ a : Tip C,
        (E ⟨Z.1,Y.1⟩).image (site C a).1 (site C a).2=(P.paid.pick (owner a)).atFree (position a)) :
    ∃ z∈Rsv.experiment A (initial PG,[]),Rsv.success A z.1=true ∧ ∀ x y,x≠y→
      (tickets C).countP (actualPairHit (E z.1) x y)≤fourthUp (hostOrder b)+11 := by
  have floor := Rsv.success_half A room
  have nz : ∀ z∈Rsv.experiment A (initial PG,[]),0≤z.2 := Rsv.experiment_nonnegative A _
  have ⟨_,M0,size⟩ := stageBTailCut_pay J num num0 (hostOrder b) large
  have rate0 : 0≤num/(hostOrder b:Rat) :=
    Rat.mul_nonneg num0 (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))
  refine choose_weighted_all_tickets _ nz E count v0 _ M0 size (Rsv.success A)
    (Rat.not_le.mp (fun h=>Rat.not_le.mpr (by grind : (1/16:Rat)<1/2) (Rat.le_trans floor h))) ?_
  intro xy hxy X hX _ X12
  have ne := (List.mem_filter.mp hxy).2
  have ne' : xy.1≠xy.2 := of_decide_eq_true ne
  have bound := unordered_from_paid Menu st σ owner position A Rsv _ rate0 p0 half X X12
    xy.1 xy.2 ne' E (Rsv.success A) nz (apart X X12 hX) (book_ready xy.1 xy.2 X X12 hX) read
  rw [stageBTail_price] at bound
  apply Rat.le_trans (weighted_event_mono _ nz _ _ ?_) bound
  intro z _ all
  have e := List.all_eq_true.mp all
  have g : Rsv.success A z.1=true := by
    cases h : X with
    | nil => rw [h] at X12; contradiction
    | cons a r =>
      have q := e a (by rw [h]; simp)
      exact (Bool.and_eq_true_iff.mp q).1
  exact Bool.and_eq_true_iff.mpr ⟨g,List.all_eq_true.mpr
    (fun a h=> (Bool.and_eq_true_iff.mp (e a h)).2)⟩

theorem choose_native_scattering_count
    (A : CalibratedHistorySpec PG J Br N K Rows Ls T U s lam r u t rb tb)
    (Rsv : ReserveFactory (G:=PG) V Cap rank p q)
    (num : Rat) (num0 : 0≤num) (p0 : 0≤p) (half : 2*p≤num/(hostOrder b:Rat))
    (room : 2*J≤N) (large : stageBTailCut J num≤hostOrder b)
    (count : (tickets C).length≤(hostOrder b)^2) (v0 : 0<hostOrder b)
    (E : (Σ z : List (History PG),List (BackupSnapshot V (Rsv.unpaid z) Cap))→Exterior C b)
    (apart : ∀ X : List (Ticket C),∀ len : X.length=12,X.Nodup →
      (∀ a∈X,∀ d∈X,a.1=d.1→a=d) →
      ∀ (i j : Fin (2*12)),owner (endpointAt X len i)=owner (endpointAt X len j)→i=j)
    (book_ready : ∀ (x y : Fin (hostOrder b)) (X : List (Ticket C)),∀ len : X.length=12,X.Nodup →
      (∀ a∈X,∀ d∈X,a.1=d.1→a=d) → ∀ orient∈labelTuples 2 12,∀ ol : orient.length=12,
      ∃ book : A.DemandBook (2*12) (num/(hostOrder b:Rat)),∀ (i : Fin (2*12)),
      @Eq (List (Fin (Menu.live st σ).length))
        (@CalibratedHistorySpec.DemandBook.coordinates n (Menu.live st σ).length PG ι J Br N K Rows Ls T U s lam r u t rb tb A (2*12)
          (num/(hostOrder b:Rat)) book i)
        (Menu.endpointCandidates st σ (owner (endpointAt X len i))
          (position (endpointAt X len i)) (endpointLabel x y orient ol i)))
    (read : ∀ (Z : List (History PG)×Rat) (Y : List (BackupSnapshot V (Rsv.unpaid Z.1) Cap)×Rat),
      Z∈histories (A.steps.map BoundedStep.trial) (initial PG,[]) →
      Y∈histories (((Rsv.plan Z.1).steps (fun _=>none)).map BoundedStep.trial) (Rsv.start Z.1) →
      Rsv.success A ⟨Z.1,Y.1⟩=true →
      ∃ (z : History PG) (u : BackupSnapshot V (Rsv.unpaid Z.1) Cap)
        (O : State (atomChoiceHypergraph (Menu.live st σ))) (P : BulkReceipt (Menu.live st σ) V O Cap),
        Z.1.getLast?=some z ∧ Y.1.getLast?=some u ∧
        @State.matching _ (Menu.live st σ).length (atomChoiceHypergraph (Menu.live st σ)) O =
          @State.matching n (Menu.live st σ).length PG z.1 ∧
        passes (A.steps.map BoundedStep.guard) Z.1=true ∧
        P.repair.paid=u.paid.paid ∧ ∀ a : Tip C,
        (E ⟨Z.1,Y.1⟩).image (site C a).1 (site C a).2=(P.paid.pick (owner a)).atFree (position a)) :
    ∃ z∈Rsv.experiment A (initial PG,[]),Rsv.success A z.1=true ∧ ∀ x y,x≠y→
      (allSevenPairs (E z.1)).countP (pairTest x y)≤fourthUp (hostOrder b)+11 := by
  obtain ⟨z,hz,ok,cap⟩ := choose_native_all_tickets Menu st σ owner position A Rsv num num0 p0 half
    room large count v0 E apart book_ready read
  exact ⟨z,hz,ok,crop_hit_to_seven (E z.1) _ cap⟩

theorem choose_native_scattering
    (A : CalibratedHistorySpec PG J Br N K Rows Ls T U s lam r u t rb tb)
    (Rsv : ReserveFactory (G:=PG) V Cap rank p q)
    (num : Rat) (num0 : 0≤num) (p0 : 0≤p) (half : 2*p≤num/(hostOrder b:Rat))
    (room : 2*J≤N) (large : stageBTailCut J num≤hostOrder b)
    (base : Exterior C b) (rows : m≤hostOrder b) (v0 : 0<hostOrder b)
    (E : (Σ z : List (History PG),List (BackupSnapshot V (Rsv.unpaid z) Cap))→Exterior C b)
    (apart : ∀ X : List (Ticket C),∀ len : X.length=12,X.Nodup →
      (∀ a∈X,∀ d∈X,a.1=d.1→a=d) →
      ∀ (i j : Fin (2*12)),owner (endpointAt X len i)=owner (endpointAt X len j)→i=j)
    (book_ready : ∀ (x y : Fin (hostOrder b)) (X : List (Ticket C)),∀ len : X.length=12,X.Nodup →
      (∀ a∈X,∀ d∈X,a.1=d.1→a=d) → ∀ orient∈labelTuples 2 12,∀ ol : orient.length=12,
      ∃ book : A.DemandBook (2*12) (num/(hostOrder b:Rat)),∀ (i : Fin (2*12)),
      @Eq (List (Fin (Menu.live st σ).length))
        (@CalibratedHistorySpec.DemandBook.coordinates n (Menu.live st σ).length PG ι J Br N K Rows Ls T U s lam r u t rb tb A (2*12)
          (num/(hostOrder b:Rat)) book i)
        (Menu.endpointCandidates st σ (owner (endpointAt X len i))
          (position (endpointAt X len i)) (endpointLabel x y orient ol i)))
    (read : ∀ (Z : List (History PG)×Rat) (Y : List (BackupSnapshot V (Rsv.unpaid Z.1) Cap)×Rat),
      Z∈histories (A.steps.map BoundedStep.trial) (initial PG,[]) →
      Y∈histories (((Rsv.plan Z.1).steps (fun _=>none)).map BoundedStep.trial) (Rsv.start Z.1) →
      Rsv.success A ⟨Z.1,Y.1⟩=true →
      ∃ (z : History PG) (u : BackupSnapshot V (Rsv.unpaid Z.1) Cap)
        (O : State (atomChoiceHypergraph (Menu.live st σ))) (P : BulkReceipt (Menu.live st σ) V O Cap),
        Z.1.getLast?=some z ∧ Y.1.getLast?=some u ∧
        @State.matching _ (Menu.live st σ).length (atomChoiceHypergraph (Menu.live st σ)) O =
          @State.matching n (Menu.live st σ).length PG z.1 ∧
        passes (A.steps.map BoundedStep.guard) Z.1=true ∧
        P.repair.paid=u.paid.paid ∧ ∀ a : Tip C,
        (E ⟨Z.1,Y.1⟩).image (site C a).1 (site C a).2=(P.paid.pick (owner a)).atFree (position a)) :
    ∃ z∈Rsv.experiment A (initial PG,[]),Rsv.success A z.1=true ∧ ∀ x y,x≠y→
      (allSevenPairs (E z.1)).countP (pairTest x y)≤fourthUp (hostOrder b)+11 := by
  exact choose_native_scattering_count Menu st σ owner position A Rsv num num0 p0 half
    room large (crop_count_le base rows) v0 E apart book_ready read

end BHPT.PathCase.StageG
