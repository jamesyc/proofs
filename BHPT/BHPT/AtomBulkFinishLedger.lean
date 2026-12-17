module
public import BHPT.AtomDeficitMatching
public import BHPT.AtomBackupFinish
public import BHPT.PinProtected
public import BHPT.OrientationModel

@[expose] public section

/-! The bulk matching and the reserve do not have to use the same candidate IDs.
The ground templates are fixed, but the two tables may have entirely different
rows.  We retain the purchases, the actual unmatched job list and its degree
bounds, not only the proposition that there was a completion. -/
namespace BHPT.AtomPrep

open Coins Nibble Binary
variable {v g j M : Nat} {S : Fin j → AtomTemplate v g}

structure BulkReceipt (T U : List (AtomChoice S)) (A : State (atomChoiceHypergraph T))
    (M : Nat) where
  repair : BackupLedger S M ((uncoveredAtomJobs T A).reverse ++ [])
  fromReserve : repair.paid ⊆ U
  paid : PaidOrdinaryAtoms S
  exactChoices : paid.choices = paidChoices T A ++ repair.paid
  byGuest : ∀ i, count (uncoveredAtomJobs T A) (atomDeficitMask S (.inl i)) ≤ M
  byAnchor : ∀ x, count (uncoveredAtomJobs T A) (atomDeficitMask S (.inr x)) ≤ M
  total : (uncoveredAtomJobs T A).length ≤ 2*M*M

theorem bulk_paid_from_table (T : List (AtomChoice S)) (A : State (atomChoiceHypergraph T)) :
    paidChoices T A ⊆ T := by
  intro t h
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
  exact List.getElem_mem e.isLt

theorem bulk_total_misses (T : List (AtomChoice S)) (A : State (atomChoiceHypergraph T))
    (η : Rat) (miss : ∀ i : Fin g,
      (count (uncoveredAtomJobs T A) (atomDeficitMask S (.inl i)) : Rat) ≤ η*(v:Rat))
    (square : (g:Rat)*(η*(v:Rat)) ≤ ((2*M*M : Nat):Rat)) :
    (uncoveredAtomJobs T A).length ≤ 2*M*M := by
  let f := load (uncoveredAtomJobs T A) (fun a => (S a).guest)
  have eq : ((List.finRange g).map f).sum = (uncoveredAtomJobs T A).length := by
    rw [← Orientation.series_map]
    exact Orientation.sum_load_range _ _
  have cap := rat_sum_map_le (List.finRange g) (fun i => (f i:Rat))
    (fun _ => η*(v:Rat)) (fun i _ => miss i)
  rw [rat_sum_const,List.length_finRange] at cap
  apply Rat.natCast_le_natCast.mp
  rw [← eq,PinColor.cast_sum_nat,List.map_map]
  exact Rat.le_trans cap square

theorem bulk_separated_tables (T U : List (AtomChoice S))
    (edgeColor : Edge v → Bool) (slotColor : Fin g × Fin v → Bool)
    (ordinaryEdge : ∀ t ∈ T, ∀ e ∈ t.edges, edgeColor e = true)
    (ordinarySlot : ∀ t ∈ T, ∀ s ∈ t.slots, slotColor s = true)
    (reserveEdge : ∀ t ∈ U, ∀ e ∈ t.edges, edgeColor e = false)
    (reserveSlot : ∀ t ∈ U, ∀ s ∈ t.slots, slotColor s = false)
    (A : State (atomChoiceHypergraph T)) (t : AtomChoice S) (ht : t ∈ U) :
    AtomReserveSafe (paidChoices T A) t := by
  apply atom_reserve_safe_from_colors _ _ edgeColor slotColor _ _ (reserveEdge t ht) (reserveSlot t ht)
  · intro e h
    obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp h
    exact ordinaryEdge a (bulk_paid_from_table T A ha) e he
  · intro s h
    obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp h
    exact ordinarySlot a (bulk_paid_from_table T A ha) s hs

/-- Preserve the exact ordinary choices. In particular, earlier marked and
edge-incidence tests on the chosen state are not replaced by existential
statements about a possibly different matching. -/
theorem backup_bulk_state (T U : List (AtomChoice S)) (A : State (atomChoiceHypergraph T))
    (K : Nat) (M0 : 0<M) (p q η : Rat) (p0 : 0≤p) (q0 : 0≤q)
    (rank : ∀ a, (S a).free ≤ K) (fixed : ∀ a, (S a).fixed ≤ 2)
    (miss : ∀ i, (count (uncoveredAtomJobs T A) (atomDeficitMask S i) : Rat) ≤ η*(v:Rat))
    (linear : η*(v:Rat) ≤ (M:Rat)) (square : (g:Rat)*(η*(v:Rat)) ≤ ((2*M*M:Nat):Rat))
    (law : ∀ a, NativeBackupLaw U a p q)
    (one : (M:Rat)*p ≤ 1/(100*((K:Rat)+1)))
    (two : (M:Rat)*(M:Rat)*q ≤ 1/(100*((K:Rat)+1)))
    (degreeRate : ∀ t∈U, ∀ x, count t.2.edges (fun e => backupTouches e x) ≤
      (if x∈t.2.slots then K+1 else 0)+(if x∈backupFixed (S := S) t.1 then 2 else 0))
    (separated : ∀ t ∈ U, AtomReserveSafe (paidChoices T A) t) :
    Nonempty (BulkReceipt T U A M) := by
  let J := uncoveredAtomJobs T A
  have total := bulk_total_misses T A η (fun i => miss (.inl i)) square
  have per (i : AtomDeficit v g) : count J (atomDeficitMask S i) ≤ M :=
    Rat.natCast_le_natCast.mp (Rat.le_trans (miss i) linear)
  let shelf := standardBackupShelf J M K M0 rank (fun a _ => fixed a)
    total (fun i => per (.inl i)) (fun x => per (.inr x))
  have room := standard_backup_pressure J K M p q p0 q0 total one two
  obtain ⟨B,sub,safe⟩ := run_native_backups U M K (2*K*M) (K*M) M shelf p q p0 q0 law
    degreeRate room (AtomReserveSafe (paidChoices T A))
    (fun _ f _ => separated _ (List.getElem_mem f.isLt)) J []
    (uncovered_jobs_distinct T A) (fun _ h => h) (BackupLedger.empty S M)
    (fun _ h => by cases h) (fun _ h => by cases h)
  have roster : (J.reverse++[]).Perm J := by simpa only [List.append_nil] using List.reverse_perm J
  refine ⟨⟨B,sub,⟨paidChoices T A ++ B.paid,?_,?_,?_⟩,rfl,
    fun i => per (.inl i), fun x => per (.inr x),total⟩⟩
  · rw [List.map_append]
    exact ((B.jobs.trans roster).append_left _).trans (uncovered_jobs_partition T A)
  · rw [List.flatMap_append]
    refine List.nodup_append.mpr ⟨paid_edges_distinct T A,B.edgesDistinct,?_⟩
    intro e old f used eq
    subst f
    obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp used
    exact (safe t ht).1 e h old
  · rw [List.flatMap_append]
    refine List.nodup_append.mpr ⟨paid_guest_slots_distinct T A,B.slotsDistinct,?_⟩
    intro e old f used eq
    subst f
    obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp used
    exact (safe t ht).2 e h old

end BHPT.AtomPrep
