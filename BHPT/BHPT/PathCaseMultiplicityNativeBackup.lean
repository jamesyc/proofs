module
public import BHPT.PathCaseMultiplicityBackupLaw
public import BHPT.AtomBackupCalibrate

@[expose] public section

/-! Taking a backup step means sampling the actual original row,
restricted to the actual barrier of the already paid jobs. It does
not mean conditioning the complete ordinary-plus-backup run on
success. -/
namespace BHPT.AtomPrep
open Coins Nibble Binary
variable {v g j : Nat} {S : Fin j→AtomTemplate v g}

theorem native_backup_half_law (T : List (AtomChoice S)) {U done : List (Fin j)}
    (M K H C W : Nat) (shelf : BackupShelf S U M K H C W) (B : BackupLedger S M done)
    (nd : done.Nodup) (sub : done⊆U) (a : Fin j) (ha : a∈U)
    (p q : Rat) (p0 : 0≤p) (q0 : 0≤q) (law : NativeBackupLaw T a p q)
    (fromTable : B.paid⊆T)
    (degreeRate : ∀ t∈T,∀ x,count t.2.edges (fun e => backupTouches e x)≤
      (if x∈t.2.slots then K+1 else 0)+(if x∈backupFixed (S := S) t.1 then 2 else 0))
    (room : (H:Rat)*p+(C:Rat)*p+((2*((K+1)*M+2*W):Nat):Rat)*p+
      ((U.length*(K+1):Nat):Rat)*q≤1/2) :
    let G := atomChoiceHypergraph T
    let barrier := backupBarrier B.paid a M
    let A := openBackupRow G barrier law.row
    let ν := openBackupWeight G barrier law.row law.weight
    (∀ f∈A,0≤ν f) ∧ (A.map ν).sum=1 ∧
      (∀ f∈A,∃ R : AtomRealization (S a),T[f.val]=⟨a,R⟩ ∧
        ∀ r∈R.footprint a,r∉barrier) ∧
      (∀ z,backupResourceLoad G A ν (freeSlotToken j (S a).guest z)≤2*p) := by
  let G := atomChoiceHypergraph T
  let barrier := backupBarrier B.paid a M
  let A := openBackupRow G barrier law.row
  let ν := openBackupWeight G barrier law.row law.weight
  have h := native_backup_barrier_sum T M K H C W shelf B nd sub a ha p q p0 q0 law fromTable degreeRate
  have half := open_backup_half G barrier law.row law.weight law.nonnegative law.total (Rat.le_trans h room)
  obtain ⟨pos,total,cap⟩ := open_backup_normalized G barrier law.row law.weight law.nonnegative half
  refine ⟨pos,total,?_,fun z=>Rat.le_trans (cap _) (Rat.mul_le_mul_of_nonneg_left (law.slotLoad z) (by decide))⟩
  intro f hf
  obtain ⟨hx,free⟩ := open_backup_legal G barrier law.row f hf
  have own := law.ownership f hx
  have safe : ∀ r∈T[f.val].2.footprint T[f.val].1,r∉barrier := fun r hr hb=>free ⟨r,hb,hr⟩
  revert own safe
  generalize e : T[f.val]=picked
  obtain ⟨b,R⟩ := picked
  intro h good
  change b=a at h
  subst b
  exact ⟨R,rfl,good⟩

theorem standard_native_backup_half_law (T : List (AtomChoice S)) {U done : List (Fin j)}
    (M K : Nat) (M0 : 0<M) (B : BackupLedger S M done)
    (nd : done.Nodup) (sub : done⊆U) (a : Fin j) (ha : a∈U)
    (p q : Rat) (p0 : 0≤p) (q0 : 0≤q) (law : NativeBackupLaw T a p q)
    (rank : ∀ a,(S a).free≤K) (fixed : ∀ a∈U,(S a).fixed≤2)
    (total : U.length≤2*M*M)
    (guests : ∀ i,count U (fun a => decide ((S a).guest=i))≤M)
    (anchors : ∀ x,count U (fun a => decide (x∈backupFixed (S := S) a))≤M)
    (one : (M:Rat)*p≤1/(100*((K:Rat)+1)))
    (two : (M:Rat)*(M:Rat)*q≤1/(100*((K:Rat)+1)))
    (fromTable : B.paid⊆T)
    (degreeRate : ∀ t∈T,∀ x,count t.2.edges (fun e => backupTouches e x)≤
      (if x∈t.2.slots then K+1 else 0)+(if x∈backupFixed (S := S) t.1 then 2 else 0)) :
    let G := atomChoiceHypergraph T
    let barrier := backupBarrier B.paid a M
    let A := openBackupRow G barrier law.row
    let ν := openBackupWeight G barrier law.row law.weight
    (∀ f∈A,0≤ν f) ∧ (A.map ν).sum=1 ∧
      (∀ f∈A,∃ R : AtomRealization (S a),T[f.val]=⟨a,R⟩ ∧
        ∀ r∈R.footprint a,r∉barrier) ∧
      (∀ z,backupResourceLoad G A ν (freeSlotToken j (S a).guest z)≤2*p) :=
  native_backup_half_law T M K (2*K*M) (K*M) M
    (standardBackupShelf U M K M0 rank fixed total guests anchors)
    B nd sub a ha p q p0 q0 law fromTable degreeRate
    (Rat.le_trans (standard_backup_pressure_bound U K M p q p0 q0 total one two) (by decide +kernel))

end BHPT.AtomPrep
