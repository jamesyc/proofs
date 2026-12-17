module
public import BHPT.AtomBackupCalibrate
public import BHPT.AtomEdgeRejoin

@[expose] public section

namespace BHPT.AtomPrep

open Coins Nibble Binary
variable {v g j : Nat} {S : Fin j→AtomTemplate v g}

def uncoveredAtomJobs (T : List (AtomChoice S)) (A : State (atomChoiceHypergraph T)) :
    List (Fin j) :=
  complement (List.finRange j) ((paidChoices T A).map Sigma.fst)

theorem uncovered_jobs_distinct (T : List (AtomChoice S)) (A : State (atomChoiceHypergraph T)) :
    (uncoveredAtomJobs T A).Nodup :=
  (List.nodup_finRange _).filter _

theorem uncovered_jobs_partition (T : List (AtomChoice S)) (A : State (atomChoiceHypergraph T)) :
    ((paidChoices T A).map Sigma.fst++uncoveredAtomJobs T A).Perm (List.finRange j) :=
  complement_partition (List.nodup_finRange _) (paid_jobs_distinct T A)
    (fun a _ => List.mem_finRange a)

def AtomReserveSafe (A : List (AtomChoice S)) (t : AtomChoice S) : Prop :=
  (∀ e∈t.edges,e∉A.flatMap AtomChoice.edges) ∧ (∀ x∈t.slots,x∉A.flatMap AtomChoice.slots)

/-- A reserved-color separation check suffices for a native
backup without requiring the slot or edge to remain active in
the approximate matching (discarded proposals may be reused). -/
theorem atom_reserve_safe_from_colors (A : List (AtomChoice S)) (t : AtomChoice S)
    (edgeColor : Edge v→Bool) (slotColor : Fin g×Fin v→Bool)
    (earlierEdges : ∀ e∈A.flatMap AtomChoice.edges,edgeColor e=true)
    (earlierSlots : ∀ z∈A.flatMap AtomChoice.slots,slotColor z=true)
    (reserveEdges : ∀ e∈t.edges,edgeColor e=false)
    (reserveSlots : ∀ z∈t.slots,slotColor z=false) : AtomReserveSafe A t := by
  constructor
  · intro e he old
    have h := earlierEdges e old
    rw [reserveEdges e he] at h
    cases h
  · intro z hz old
    have h := earlierSlots z old
    rw [reserveSlots z hz] at h
    cases h

theorem join_frozen_native_atoms (T : List (AtomChoice S)) (A : State (atomChoiceHypergraph T))
    (M : Nat) (done : List (Fin j)) (B : BackupLedger S M done)
    (roster : done.Perm (uncoveredAtomJobs T A))
    (safe : ∀ t∈B.paid,AtomReserveSafe (paidChoices T A) t) :
    Nonempty (PaidOrdinaryAtoms S) := by
  refine ⟨⟨paidChoices T A++B.paid, ?_, ?_, ?_⟩⟩
  · rw [List.map_append]
    exact ((B.jobs.trans roster).append_left _).trans (uncovered_jobs_partition T A)
  · rw [List.flatMap_append]
    refine List.nodup_append.mpr ⟨paid_edges_distinct T A,B.edgesDistinct,?_⟩
    intro e old f new eq
    subst f
    obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp new
    exact (safe t ht).1 e h old
  · rw [List.flatMap_append]
    refine List.nodup_append.mpr ⟨paid_guest_slots_distinct T A,B.slotsDistinct,?_⟩
    intro x old y new eq
    subst y
    obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp new
    exact (safe t ht).2 x h old

/-- Actual §7 completion of the ordinary matching under precisely
the two reserved-position bounds and the residual stock budget.
Both stages use the same original candidate table. -/
theorem complete_frozen_native_atoms (T : List (AtomChoice S)) (A : State (atomChoiceHypergraph T))
    (M K : Nat) (M0 : 0<M) (p q : Rat) (p0 : 0≤p) (q0 : 0≤q)
    (rank : ∀ a,(S a).free≤K)
    (fixed : ∀ a∈uncoveredAtomJobs T A,(S a).fixed≤2)
    (total : (uncoveredAtomJobs T A).length≤2*M*M)
    (guests : ∀ i,count (uncoveredAtomJobs T A) (fun a => decide ((S a).guest=i))≤M)
    (anchors : ∀ x,count (uncoveredAtomJobs T A)
      (fun a => decide (x∈backupFixed (S := S) a))≤M)
    (law : ∀ a,NativeBackupLaw T a p q)
    (one : (M:Rat)*p≤1/(100*((K:Rat)+1)))
    (two : (M:Rat)*(M:Rat)*q≤1/(100*((K:Rat)+1)))
    (degreeRate : ∀ t∈T,∀ x,count t.2.edges (fun e => backupTouches e x)≤
      (if x∈t.2.slots then K+1 else 0)+(if x∈backupFixed (S := S) t.1 then 2 else 0))
    (separated : ∀ a,∀ f∈(law a).row,AtomReserveSafe (paidChoices T A) T[f.val]) :
    Nonempty (PaidOrdinaryAtoms S) := by
  let U := uncoveredAtomJobs T A
  let shelf := standardBackupShelf U M K M0 rank fixed total guests anchors
  have room := standard_backup_pressure U K M p q p0 q0 total one two
  obtain ⟨B,_,legal⟩ := run_native_backups T M K (2*K*M) (K*M) M shelf
    p q p0 q0 law degreeRate room (AtomReserveSafe (paidChoices T A)) separated U []
    (uncovered_jobs_distinct T A) (fun _ h => h) (BackupLedger.empty S M) (fun _ h => by cases h)
    (fun _ h => by cases h)
  have W : (U.reverse++[]).Perm U := by simpa only [List.append_nil] using (List.reverse_perm U)
  exact join_frozen_native_atoms T A M _ B W legal

end BHPT.AtomPrep
