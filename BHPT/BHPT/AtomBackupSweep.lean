module
public import BHPT.AtomBackupDegree

@[expose] public section

namespace BHPT.AtomPrep

open Coins Nibble Binary
variable {v g j : Nat} {S : Fin j→AtomTemplate v g}

structure NativeBackupLaw (T : List (AtomChoice S)) (a : Fin j) (p q : Rat) where
  row : List (Fin T.length)
  weight : Fin T.length→Rat
  nonnegative : ∀ f∈row,0≤weight f
  total : (row.map weight).sum=1
  ownership : ∀ f∈row,(T[f.val]).1=a
  slotLoad : ∀ z,backupResourceLoad (atomChoiceHypergraph T) row weight
    (freeSlotToken j (S a).guest z)≤p
  attachmentLoad : ∀ e : Edge v,(backupFixed (S := S) a).any (backupTouches e)=true→
    backupResourceLoad (atomChoiceHypergraph T) row weight (physicalToken j e)≤p
  internalLoad : ∀ e : Edge v,(backupFixed (S := S) a).any (backupTouches e)=false→
    backupResourceLoad (atomChoiceHypergraph T) row weight (physicalToken j e)≤q

/-- Bounds refer to the frozen list of uncovered jobs, not the
later choices of embeddings. H, C, and W cap hot hosts, same-guest
new slots, and previously exposed attachments respectively. -/
structure BackupShelf (S : Fin j→AtomTemplate v g) (U : List (Fin j)) (M K H C W : Nat) where
  forestRank : ∀ a,(S a).free≤K
  onlyTwoAnchors : ∀ a∈U,(S a).fixed≤2
  hotCharge : U.length*K<M*(H+1)
  guestCharge : ∀ i,count U (fun a => decide ((S a).guest=i))*K≤C
  attachCharge : ∀ x,count U (fun a => decide (x∈backupFixed (S := S) a))≤W

theorem BackupLedger.count_against_frozen {done U : List (Fin j)} {M : Nat}
    (B : BackupLedger S M done) (nd : done.Nodup) (sub : done ⊆ U) (f : Fin j→Bool) :
    count B.paid (fun a => f a.1)≤count U f := by
  rw [B.job_roster]
  exact count_of_subset nd sub f

theorem native_backup_barrier_sum (T : List (AtomChoice S)) {U done : List (Fin j)}
    (M K H C W : Nat) (shelf : BackupShelf S U M K H C W) (B : BackupLedger S M done)
    (nd : done.Nodup) (sub : done⊆U) (a : Fin j) (ha : a∈U)
    (p q : Rat) (p0 : 0≤p) (q0 : 0≤q) (law : NativeBackupLaw T a p q)
    (fromTable : B.paid⊆T)
    (degreeRate : ∀ t∈T,∀ x,count t.2.edges (fun e => backupTouches e x)≤
      (if x∈t.2.slots then K+1 else 0)+(if x∈backupFixed (S := S) t.1 then 2 else 0))
    : ((backupBarrier B.paid a M).map
        (backupResourceLoad (atomChoiceHypergraph T) law.row law.weight)).sum≤
      (H:Rat)*p+(C:Rat)*p+((2*((K+1)*M+2*W):Nat):Rat)*p+
      ((U.length*(K+1):Nat):Rat)*q := by
  let D := (K+1)*M+2*W
  have length : B.paid.length≤U.length := by
    rw [B.job_count]
    exact nd.length_le_of_subset sub
  have G : B.paid.length*K<M*(H+1) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right K length) shelf.hotCharge
  have C' : count B.paid (fun t => decide ((S t.1).guest=(S a).guest))*K≤C :=
    Nat.le_trans (Nat.mul_le_mul_right K (B.count_against_frozen nd sub (fun t => decide ((S t).guest=(S a).guest)))) (shelf.guestCharge (S a).guest)
  have d (x : Fin v) (_hx : x∈backupFixed (S := S) a) :
      count (backupEdges B.paid) (fun e => backupTouches e x)≤D := by
    have Bx := backup_degree_credit B.paid K x (fun t ht => degreeRate t (fromTable ht) x)
    have Cx := B.count_against_frozen nd sub (fun a => decide (x∈backupFixed (S := S) a))
    exact Nat.le_trans Bx (Nat.add_le_add
      (Nat.mul_le_mul_left (K+1) (B.hostCap x))
      (Nat.mul_le_mul_left 2 (Nat.le_trans Cx (shelf.attachCharge x))))

  have x := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
    (Nat.mul_le_mul_right D (shelf.onlyTwoAnchors a ha))) p0
  have y := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
    (Nat.mul_le_mul_right (K+1) length)) q0
  have charge := real_backup_barrier_sum T B a law.row law.weight
    K H C D shelf.forestRank G C' d p q p0 q0
    (fun z _ => law.slotLoad z) (fun z _ => law.slotLoad z)
    (fun e he => law.attachmentLoad e (List.mem_filter.mp he).2)
    (fun e he => law.internalLoad e (by
      have h := (List.mem_filter.mp he).2
      cases q : (backupFixed (S := S) a).any (backupTouches e) <;> simp_all))
  change _≤(H:Rat)*p+(C:Rat)*p+((2*D:Nat):Rat)*p+_
  grind

/-- At every step of the real sweep, a normalized row and the
frozen size budgets give a legal unused candidate. The residual
blockers may depend on all previous backup choices. -/
theorem next_native_backup (T : List (AtomChoice S)) {U done : List (Fin j)}
    (M K H C W : Nat) (shelf : BackupShelf S U M K H C W) (B : BackupLedger S M done)
    (nd : done.Nodup) (sub : done⊆U) (a : Fin j) (ha : a∈U)
    (p q : Rat) (p0 : 0≤p) (q0 : 0≤q) (law : NativeBackupLaw T a p q)
    (fromTable : B.paid⊆T)
    (degreeRate : ∀ t∈T,∀ x,count t.2.edges (fun e => backupTouches e x)≤
      (if x∈t.2.slots then K+1 else 0)+(if x∈backupFixed (S := S) t.1 then 2 else 0))
    (room : (H:Rat)*p+(C:Rat)*p+((2*((K+1)*M+2*W):Nat):Rat)*p+
      ((U.length*(K+1):Nat):Rat)*q<1) :
    ∃ f∈law.row,∃ R : AtomRealization (S a), T[f.val]=(⟨a,R⟩ : AtomChoice S) ∧
      ∀ r∈R.footprint a,r∉backupBarrier B.paid a M := by
  have cost := native_backup_barrier_sum T M K H C W shelf B nd sub a ha p q p0 q0 law fromTable degreeRate
  obtain ⟨f,hf,legal⟩ :=
    choose_unblocked_backup (atomChoiceHypergraph T) (backupBarrier B.paid a M)
      law.row law.weight law.nonnegative law.total (by grind)
  have E := law.ownership f hf
  change ∀ r∈T[f.val].2.footprint T[f.val].1,r∉backupBarrier B.paid a M at legal
  revert E legal
  generalize e : T[f.val]=picked
  obtain ⟨b,R⟩ := picked
  intro h legal
  change b=a at h
  subst b
  exact ⟨f,hf,R,e,legal⟩

/-- Actual full repair order. The fixed predicate lets the caller
freeze the reserve-edge colors and disjointness from the ordinary
matching, before any of the possible repair histories occur. -/
theorem run_native_backups (T : List (AtomChoice S)) {U : List (Fin j)}
    (M K H C W : Nat) (shelf : BackupShelf S U M K H C W)
    (p q : Rat) (p0 : 0≤p) (q0 : 0≤q) (law : ∀ a,NativeBackupLaw T a p q)
    (degreeRate : ∀ t∈T,∀ x,count t.2.edges (fun e => backupTouches e x)≤
      (if x∈t.2.slots then K+1 else 0)+(if x∈backupFixed (S := S) t.1 then 2 else 0))
    (room : (H:Rat)*p+(C:Rat)*p+((2*((K+1)*M+2*W):Nat):Rat)*p+
      ((U.length*(K+1):Nat):Rat)*q<1)
    (ordinarySafe : AtomChoice S→Prop)
    (preserved : ∀ a,∀ f∈(law a).row,ordinarySafe T[f.val])
    (todo done : List (Fin j)) (good : (done++todo).Nodup) (inU : done++todo ⊆ U)
    (B : BackupLedger S M done) (fromT : B.paid⊆T) (safe : ∀ t∈B.paid,ordinarySafe t) :
    ∃ Z : BackupLedger S M (todo.reverse++done),
      Z.paid⊆T ∧ (∀ t∈Z.paid,ordinarySafe t) := by
  induction todo generalizing done with
  | nil => exact ⟨B,fromT,safe⟩
  | cons a todo ih =>
    have ys := List.nodup_append.mp good
    have adone : a∉done := fun e => ys.2.2 a e a (List.mem_cons_self ..) rfl
    have ha : a∈U := inU (List.mem_append_right _ (List.mem_cons_self ..))
    obtain ⟨f,hf,R,he,reserve⟩ := next_native_backup T M K H C W shelf B ys.1
      (fun _ x => inU (List.mem_append_left _ x)) a ha p q p0 q0 (law a)
      fromT degreeRate room
    let C' := B.purchase a R reserve
    have set : (a::done)++todo ⊆ U := by
      intro x hx
      rw [List.cons_append] at hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ha
      · exact inU ((List.mem_append.mp hx).elim (fun e => List.mem_append_left _ e)
          (fun e => List.mem_append_right _ (List.mem_cons_of_mem _ e)))
    have ds : ((a::done)++todo).Nodup := by
      rw [List.cons_append]
      refine List.nodup_cons.mpr ⟨?_,?_⟩
      · intro e
        exact (List.mem_append.mp e).elim adone (List.nodup_cons.mp ys.2.1).1
      · exact List.nodup_append.mpr ⟨ys.1,(List.nodup_cons.mp ys.2.1).2,
          fun x hx y hy e => ys.2.2 x hx y (List.mem_cons_of_mem _ hy) e⟩
    have eT : (⟨a,R⟩ : AtomChoice S)∈T := he ▸ List.getElem_mem f.isLt
    have eSafe : ordinarySafe (⟨a,R⟩ : AtomChoice S) := he ▸ preserved a f hf
    have subT : C'.paid ⊆ T := fun _ hx =>
      (List.mem_cons.mp hx).elim (fun eq => eq.symm ▸ eT) (fun mem => fromT mem)
    have stable : ∀ t∈C'.paid,ordinarySafe t := fun _ hx =>
      (List.mem_cons.mp hx).elim (fun eq => eq.symm ▸ eSafe) (fun mem => safe _ mem)
    have e : (a::todo).reverse++done=todo.reverse++(a::done) := by
      simp [List.reverse_cons,List.append_assoc]
    rw [e]
    exact ih (a::done) ds set C' subT stable

end BHPT.AtomPrep
