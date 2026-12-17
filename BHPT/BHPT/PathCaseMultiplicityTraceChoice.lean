module
public import BHPT.PathCaseMultiplicitySelect

@[expose] public section

/-! A deterministic readout of the original experiment: a successful
outcome supplies its own certified placement. Off the support the
fallback is never counted, and is not a second sampled packing. -/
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

structure CertifiedPlacement
    (Rsv : ReserveFactory (G:=PG) V Cap rank p q)
    (z : Σ h : List (History PG),List (BackupSnapshot V (Rsv.unpaid h) Cap))
    (post : Exterior C b→PaidOrdinaryAtoms Fatom→Prop) where
  ending : History PG
  backup : BackupSnapshot V (Rsv.unpaid z.1) Cap
  ordinary : State (atomChoiceHypergraph (Menu.live st σ))
  receipt : BulkReceipt (Menu.live st σ) V ordinary Cap
  finish : Exterior C b
  ordinaryLast : z.1.getLast?=some ending
  backupLast : z.2.getLast?=some backup
  direct : @State.matching _ (Menu.live st σ).length (atomChoiceHypergraph (Menu.live st σ)) ordinary =
    @State.matching n (Menu.live st σ).length PG ending.1
  reservePaid : receipt.repair.paid=backup.paid.paid
  read : ∀ a : Tip C,finish.image (site C a).1 (site C a).2=
    (receipt.paid.pick (owner a)).atFree (position a)
  checked : post finish receipt.paid

theorem positive_event_support {X : Type} (H : List (X×Rat)) (ok : X→Bool)
    (pos : 0<weightedEvent H ok) : ∃ z∈H,ok z.1=true := by
  classical
  apply Classical.byContradiction
  intro h
  unfold weightedEvent at pos
  have zero : H.map (fun z=>z.2*indicator (ok z.1))=H.map (fun _=>0) := by
    apply List.map_congr_left
    intro z hz
    have eq : ok z.1=false := Bool.eq_false_iff.mpr (fun r=>h ⟨z,hz,r⟩)
    simp only [eq,indicator,Bool.false_eq_true,ite_false,Rat.mul_zero]
  rw [zero,rat_sum_const,Rat.mul_zero] at pos
  exact Rat.lt_irrefl pos

theorem select_certificate_all_tickets
    (A : CalibratedHistorySpec PG J Br N K Rows Ls T U s lam r u t rb tb)
    (Rsv : ReserveFactory (G:=PG) V Cap rank p q)
    (num : Rat) (num0 : 0≤num) (p0 : 0≤p) (half : 2*p≤num/(hostOrder b:Rat))
    (room : 2*J≤N) (large : stageBTailCut J num≤hostOrder b)
    (available : m≤hostOrder b ∨ (tickets C).length≤(hostOrder b)^2) (v0 : 0<hostOrder b)
    (post : Exterior C b→PaidOrdinaryAtoms Fatom→Prop)
    (mk : ∀ (Z : List (History PG)×Rat) (Y : List (BackupSnapshot V (Rsv.unpaid Z.1) Cap)×Rat),
      Z∈histories (A.steps.map BoundedStep.trial) (initial PG,[]) →
      Y∈histories (((Rsv.plan Z.1).steps (fun _=>none)).map BoundedStep.trial) (Rsv.start Z.1) →
      Rsv.success A ⟨Z.1,Y.1⟩=true →
      Nonempty (CertifiedPlacement Menu st σ owner position Rsv ⟨Z.1,Y.1⟩ post))
    (apart : ∀ X : List (Ticket C),∀ len : X.length=12,X.Nodup →
      (∀ a∈X,∀ d∈X,a.1=d.1→a=d) →
      ∀ (i j : Fin (2*12)),owner (endpointAt X len i)=owner (endpointAt X len j)→i=j)
    (books : ∀ (x y : Fin (hostOrder b)) (X : List (Ticket C)),∀ len : X.length=12,X.Nodup →
      (∀ a∈X,∀ d∈X,a.1=d.1→a=d) → ∀ orient∈labelTuples 2 12,∀ ol : orient.length=12,
      ∃ book : A.DemandBook (2*12) (num/(hostOrder b:Rat)),∀ (i : Fin (2*12)),
      @Eq (List (Fin (Menu.live st σ).length))
        (@CalibratedHistorySpec.DemandBook.coordinates n (Menu.live st σ).length PG ι J Br N K Rows Ls T U s lam r u t rb tb A (2*12)
          (num/(hostOrder b:Rat)) book i)
        (Menu.endpointCandidates st σ (owner (endpointAt X len i))
          (position (endpointAt X len i)) (endpointLabel x y orient ol i))) :
    ∃ z∈Rsv.experiment A (initial PG,[]),Rsv.success A z.1=true ∧
      ∃ cert : CertifiedPlacement Menu st σ owner position Rsv z.1 post,
      ∀ x y,x≠y→(tickets C).countP (actualPairHit cert.finish x y)≤fourthUp (hostOrder b)+11 := by
  classical
  let Law := Rsv.experiment A (initial PG,[])
  let good := Rsv.success A
  have realized (z : (Σ h : List (History PG),List (BackupSnapshot V (Rsv.unpaid h) Cap))×Rat)
      (h : z∈Law) (ok : good z.1=true) :
      Nonempty (CertifiedPlacement Menu st σ owner position Rsv z.1 post) := by
    unfold Law ReserveFactory.experiment jointOutcomes bindOutcomes at h
    obtain ⟨Z,hZ,Ys⟩ := List.mem_flatMap.mp h
    obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp Ys
    exact mk Z Y hZ hY ok
  obtain ⟨z₀,h₀,ok₀⟩ := positive_event_support Law good
    (Rat.not_le.mp (fun h=>Rat.not_le.mpr (by grind : (0:Rat)<1/2) (Rat.le_trans (Rsv.success_half A room) h)))
  let baseline := (Classical.choice (realized z₀ h₀ ok₀)).finish
  let E := fun z => if h : Nonempty (CertifiedPlacement Menu st σ owner position Rsv z post)
    then (Classical.choice h).finish else baseline
  have read (Z : List (History PG)×Rat) (Y : List (BackupSnapshot V (Rsv.unpaid Z.1) Cap)×Rat)
      (hZ : Z∈histories (A.steps.map BoundedStep.trial) (initial PG,[]))
      (hY : Y∈histories (((Rsv.plan Z.1).steps (fun _=>none)).map BoundedStep.trial) (Rsv.start Z.1))
      (ok : good ⟨Z.1,Y.1⟩=true) :
      ∃ (z : History PG) (u : BackupSnapshot V (Rsv.unpaid Z.1) Cap)
        (O : State (atomChoiceHypergraph (Menu.live st σ))) (P : BulkReceipt (Menu.live st σ) V O Cap),
        Z.1.getLast?=some z ∧ Y.1.getLast?=some u ∧
        @State.matching _ (Menu.live st σ).length (atomChoiceHypergraph (Menu.live st σ)) O =
          @State.matching n (Menu.live st σ).length PG z.1 ∧
        passes (A.steps.map BoundedStep.guard) Z.1=true ∧ P.repair.paid=u.paid.paid ∧ ∀ a : Tip C,
        (E ⟨Z.1,Y.1⟩).image (site C a).1 (site C a).2=(P.paid.pick (owner a)).atFree (position a) := by
    let cert := Classical.choice (mk Z Y hZ hY ok)
    refine ⟨cert.ending,cert.backup,cert.ordinary,cert.receipt,cert.ordinaryLast,cert.backupLast,cert.direct,
      (Bool.and_eq_true_iff.mp ok).1,cert.reservePaid,?_⟩
    intro a
    simpa only [E,dite_eq_left (mk Z Y hZ hY ok)] using cert.read a
  have count := available.elim (crop_count_le baseline) id
  obtain ⟨z,hz,ok,mul⟩ := choose_native_all_tickets Menu st σ owner position A Rsv num num0 p0 half
    room large count v0 E apart books read
  let p := realized z hz ok
  refine ⟨z,hz,ok,Classical.choice p,?_⟩
  simpa only [E,dite_eq_left p] using mul

theorem select_certificate_count
    (A : CalibratedHistorySpec PG J Br N K Rows Ls T U s lam r u t rb tb)
    (Rsv : ReserveFactory (G:=PG) V Cap rank p q)
    (num : Rat) (num0 : 0≤num) (p0 : 0≤p) (half : 2*p≤num/(hostOrder b:Rat))
    (room : 2*J≤N) (large : stageBTailCut J num≤hostOrder b)
    (available : m≤hostOrder b ∨ (tickets C).length≤(hostOrder b)^2) (v0 : 0<hostOrder b)
    (post : Exterior C b→PaidOrdinaryAtoms Fatom→Prop)
    (mk : ∀ (Z : List (History PG)×Rat) (Y : List (BackupSnapshot V (Rsv.unpaid Z.1) Cap)×Rat),
      Z∈histories (A.steps.map BoundedStep.trial) (initial PG,[]) →
      Y∈histories (((Rsv.plan Z.1).steps (fun _=>none)).map BoundedStep.trial) (Rsv.start Z.1) →
      Rsv.success A ⟨Z.1,Y.1⟩=true →
      Nonempty (CertifiedPlacement Menu st σ owner position Rsv ⟨Z.1,Y.1⟩ post))
    (apart : ∀ X : List (Ticket C),∀ len : X.length=12,X.Nodup →
      (∀ a∈X,∀ d∈X,a.1=d.1→a=d) →
      ∀ (i j : Fin (2*12)),owner (endpointAt X len i)=owner (endpointAt X len j)→i=j)
    (books : ∀ (x y : Fin (hostOrder b)) (X : List (Ticket C)),∀ len : X.length=12,X.Nodup →
      (∀ a∈X,∀ d∈X,a.1=d.1→a=d) → ∀ orient∈labelTuples 2 12,∀ ol : orient.length=12,
      ∃ book : A.DemandBook (2*12) (num/(hostOrder b:Rat)),∀ (i : Fin (2*12)),
      @Eq (List (Fin (Menu.live st σ).length))
        (@CalibratedHistorySpec.DemandBook.coordinates n (Menu.live st σ).length PG ι J Br N K Rows Ls T U s lam r u t rb tb A (2*12)
          (num/(hostOrder b:Rat)) book i)
        (Menu.endpointCandidates st σ (owner (endpointAt X len i))
          (position (endpointAt X len i)) (endpointLabel x y orient ol i))) :
    ∃ z∈Rsv.experiment A (initial PG,[]),Rsv.success A z.1=true ∧
      ∃ cert : CertifiedPlacement Menu st σ owner position Rsv z.1 post,
      ∀ x y,x≠y→(allSevenPairs cert.finish).countP (pairTest x y)≤fourthUp (hostOrder b)+11 := by
  obtain ⟨z,hz,ok,cert,cap⟩ := select_certificate_all_tickets Menu st σ owner position A Rsv
    num num0 p0 half room large available v0 post mk apart books
  exact ⟨z,hz,ok,cert,crop_hit_to_seven cert.finish _ cap⟩

theorem select_certificate
    (A : CalibratedHistorySpec PG J Br N K Rows Ls T U s lam r u t rb tb)
    (Rsv : ReserveFactory (G:=PG) V Cap rank p q)
    (num : Rat) (num0 : 0≤num) (p0 : 0≤p) (half : 2*p≤num/(hostOrder b:Rat))
    (room : 2*J≤N) (large : stageBTailCut J num≤hostOrder b)
    (rows : m≤hostOrder b) (v0 : 0<hostOrder b)
    (post : Exterior C b→PaidOrdinaryAtoms Fatom→Prop)
    (mk : ∀ (Z : List (History PG)×Rat) (Y : List (BackupSnapshot V (Rsv.unpaid Z.1) Cap)×Rat),
      Z∈histories (A.steps.map BoundedStep.trial) (initial PG,[]) →
      Y∈histories (((Rsv.plan Z.1).steps (fun _=>none)).map BoundedStep.trial) (Rsv.start Z.1) →
      Rsv.success A ⟨Z.1,Y.1⟩=true →
      Nonempty (CertifiedPlacement Menu st σ owner position Rsv ⟨Z.1,Y.1⟩ post))
    (apart : ∀ X : List (Ticket C),∀ len : X.length=12,X.Nodup →
      (∀ a∈X,∀ d∈X,a.1=d.1→a=d) →
      ∀ (i j : Fin (2*12)),owner (endpointAt X len i)=owner (endpointAt X len j)→i=j)
    (books : ∀ (x y : Fin (hostOrder b)) (X : List (Ticket C)),∀ len : X.length=12,X.Nodup →
      (∀ a∈X,∀ d∈X,a.1=d.1→a=d) → ∀ orient∈labelTuples 2 12,∀ ol : orient.length=12,
      ∃ book : A.DemandBook (2*12) (num/(hostOrder b:Rat)),∀ (i : Fin (2*12)),
      @Eq (List (Fin (Menu.live st σ).length))
        (@CalibratedHistorySpec.DemandBook.coordinates n (Menu.live st σ).length PG ι J Br N K Rows Ls T U s lam r u t rb tb A (2*12)
          (num/(hostOrder b:Rat)) book i)
        (Menu.endpointCandidates st σ (owner (endpointAt X len i))
          (position (endpointAt X len i)) (endpointLabel x y orient ol i))) :
    ∃ z∈Rsv.experiment A (initial PG,[]),Rsv.success A z.1=true ∧
      ∃ cert : CertifiedPlacement Menu st σ owner position Rsv z.1 post,
      ∀ x y,x≠y→(allSevenPairs cert.finish).countP (pairTest x y)≤fourthUp (hostOrder b)+11 := by
  exact select_certificate_count Menu st σ owner position A Rsv num num0 p0 half room large
    (.inl rows) v0 post mk apart books

end BHPT.PathCase.StageG
