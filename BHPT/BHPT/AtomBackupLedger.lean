module
public import BHPT.AtomBackupStock

@[expose] public section

namespace BHPT.AtomPrep

open Coins Nibble Binary
variable {v g j : Nat} {S : Fin j→AtomTemplate v g}

/-- Only the actually purchased backup copies count as used. The
uncovered-job labels are tracked separately from paid resource lists. -/
structure BackupLedger (S : Fin j→AtomTemplate v g) (M : Nat) (done : List (Fin j)) where
  paid : List (AtomChoice S)
  jobs : (paid.map Sigma.fst).Perm done
  edgesDistinct : (backupEdges paid).Nodup
  slotsDistinct : (paid.flatMap AtomChoice.slots).Nodup
  hostCap : ∀ x,load (backupPlaced paid) id x≤M

def BackupLedger.empty (S : Fin j→AtomTemplate v g) (M : Nat) : BackupLedger S M [] where
  paid := []
  jobs := .nil
  edgesDistinct := .nil
  slotsDistinct := .nil
  hostCap := fun _ => Nat.zero_le _

theorem member_backup_guest_tips (P : List (AtomChoice S)) {i : Fin g} {z : Fin v}
    (h : (i,z)∈P.flatMap AtomChoice.slots) : z∈backupGuestTips P i := by
  obtain ⟨b,hb,bused⟩ := List.mem_flatMap.mp h
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp bused
  have p := Prod.mk.inj eq
  exact List.mem_flatMap.mpr ⟨b,List.mem_filter.mpr ⟨hb,decide_eq_true p.1⟩,p.2 ▸ hy⟩

/-- Paying a selected backup at this step never touches a used
guest slot, a used physical edge, or a saturated new host. -/
def BackupLedger.purchase {M : Nat} {done : List (Fin j)} (B : BackupLedger S M done)
    (a : Fin j) (R : AtomRealization (S a))
    (fresh : ∀ r∈R.footprint a,r∉backupBarrier B.paid a M) :
    BackupLedger S M (a::done) where
  paid := ⟨a,R⟩::B.paid
  jobs := B.jobs.cons _
  edgesDistinct := by
    unfold backupEdges
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨R.edges_distinct,B.edgesDistinct,?_⟩
    intro e eNew f fOld eq
    subst f
    exact fresh _ (R.edge_in_footprint a eNew) (backup_barrier_covers_edges B.paid a M fOld)
  slotsDistinct := by
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨AtomChoice.slots_distinct _,B.slotsDistinct,?_⟩
    intro e eNew f fOld eq
    subst f
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp eNew
    exact fresh _ (R.slot_in_footprint a hz)
      (backup_barrier_covers_slot B.paid a M (member_backup_guest_tips B.paid fOld))
  hostCap := backup_step_keeps_host_cap B.paid a R M B.hostCap fresh

theorem BackupLedger.job_count {M : Nat} {done : List (Fin j)} (B : BackupLedger S M done) :
    B.paid.length=done.length := by
  simpa only [List.length_map] using B.jobs.length_eq

theorem BackupLedger.job_roster {M : Nat} {done : List (Fin j)} (B : BackupLedger S M done)
    (f : Fin j→Bool) :
    count B.paid (fun a => f a.1)=count done f := by
  have z := (B.jobs.filter f).length_eq
  simpa only [count,List.filter_map,List.length_map,Function.comp_def] using z

theorem real_backup_barrier_sum (T : List (AtomChoice S)) {M : Nat} {done : List (Fin j)}
    (B : BackupLedger S M done) (a : Fin j)
    (L : List (Fin T.length)) (w : Fin T.length→Rat)
    (K H C D : Nat) (rank : ∀ a,(S a).free≤K)
    (global : B.paid.length*K<M*(H+1))
    (guest : count B.paid (fun t => decide ((S t.1).guest=(S a).guest))*K≤C)
    (degree : ∀ x∈backupFixed (S := S) a,count (backupEdges B.paid) (fun e => backupTouches e x)≤D)
    (p q : Rat) (p0 : 0≤p) (q0 : 0≤q)
    (one₁ : ∀ x∈backupHot B.paid M,
      backupResourceLoad (atomChoiceHypergraph T) L w (freeSlotToken j (S a).guest x)≤p)
    (one₂ : ∀ x∈backupGuestTips B.paid (S a).guest,
      backupResourceLoad (atomChoiceHypergraph T) L w (freeSlotToken j (S a).guest x)≤p)
    (one₃ : ∀ e∈backupAnchored B.paid a,
      backupResourceLoad (atomChoiceHypergraph T) L w (physicalToken j e)≤p)
    (two : ∀ e∈backupOther B.paid a,
      backupResourceLoad (atomChoiceHypergraph T) L w (physicalToken j e)≤q)
    : ((backupBarrier B.paid a M).map (backupResourceLoad (atomChoiceHypergraph T) L w)).sum≤
      (H:Rat)*p+(C:Rat)*p+(((S a).fixed*D:Nat):Rat)*p+
      ((B.paid.length*(K+1):Nat):Rat)*q := by
  let A₁ := (backupHot B.paid M).map (freeSlotToken j (S a).guest)
  let A₂ := (backupGuestTips B.paid (S a).guest).map (freeSlotToken j (S a).guest)
  let A₃ := (backupAnchored B.paid a).map (physicalToken (g := g) j)
  let A₄ := (backupOther B.paid a).map (physicalToken (g := g) j)
  have m₁ : A₁.length≤H := by
    simpa only [A₁,List.length_map] using backup_hot_limit B.paid K M H rank global
  have m₂ : A₂.length≤C := by
    simpa only [A₂,List.length_map] using
      Nat.le_trans (backup_guest_tip_limit B.paid (S a).guest K rank) guest
  have m₃ : A₃.length≤(S a).fixed*D := by
    simpa only [A₃,List.length_map] using backup_anchored_edge_limit B.paid a D degree
  have m₄ : A₄.length≤B.paid.length*(K+1) := by
    simpa only [A₄,List.length_map] using backup_other_edge_limit B.paid a K rank
  have b₁ u (hu : u∈A₁) : backupResourceLoad (atomChoiceHypergraph T) L w u≤p := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    exact one₁ x hx
  have b₂ u (hu : u∈A₂) : backupResourceLoad (atomChoiceHypergraph T) L w u≤p := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    exact one₂ x hx
  have b₃ u (hu : u∈A₃) : backupResourceLoad (atomChoiceHypergraph T) L w u≤p := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    exact one₃ x hx
  have b₄ u (hu : u∈A₄) : backupResourceLoad (atomChoiceHypergraph T) L w u≤q := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    exact two x hx
  change ((((A₁++A₂)++A₃)++A₄).map
    (backupResourceLoad (atomChoiceHypergraph T) L w)).sum≤_
  simp only [List.map_append,List.sum_append]
  exact rat_add_le (rat_add_le (rat_add_le
    (Rat.le_trans (sum_backup_bounds _ L w A₁ p b₁)
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr m₁) p0))
    (Rat.le_trans (sum_backup_bounds _ L w A₂ p b₂)
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr m₂) p0)))
    (Rat.le_trans (sum_backup_bounds _ L w A₃ p b₃)
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr m₃) p0)))
    (Rat.le_trans (sum_backup_bounds _ L w A₄ q b₄)
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr m₄) q0))

/-- Use the actual barrier of the current repair history. The four
masses are paid against one position (hot/same guest/anchor) or
two new positions (edges with neither endpoint an anchor). -/
theorem choose_real_backup (T : List (AtomChoice S)) {M : Nat} {done : List (Fin j)}
    (B : BackupLedger S M done) (a : Fin j)
    (L : List (Fin T.length)) (w : Fin T.length→Rat)
    (pos : ∀ f∈L,0≤w f) (mass : (L.map w).sum=1)
    (isJob : ∀ f∈L,T[f.val].1=a)
    (K H C D : Nat) (rank : ∀ a,(S a).free≤K)
    (global : B.paid.length*K<M*(H+1))
    (guest : count B.paid (fun t => decide ((S t.1).guest=(S a).guest))*K≤C)
    (degree : ∀ x∈backupFixed (S := S) a,count (backupEdges B.paid) (fun e => backupTouches e x)≤D)
    (p q : Rat) (p0 : 0≤p) (q0 : 0≤q)
    (one₁ : ∀ x∈backupHot B.paid M,
      backupResourceLoad (atomChoiceHypergraph T) L w (freeSlotToken j (S a).guest x)≤p)
    (one₂ : ∀ x∈backupGuestTips B.paid (S a).guest,
      backupResourceLoad (atomChoiceHypergraph T) L w (freeSlotToken j (S a).guest x)≤p)
    (one₃ : ∀ e∈backupAnchored B.paid a,
      backupResourceLoad (atomChoiceHypergraph T) L w (physicalToken j e)≤p)
    (two : ∀ e∈backupOther B.paid a,
      backupResourceLoad (atomChoiceHypergraph T) L w (physicalToken j e)≤q)
    (room : (H:Rat)*p+(C:Rat)*p+(((S a).fixed*D:Nat):Rat)*p+
      ((B.paid.length*(K+1):Nat):Rat)*q<1) :
    ∃ f∈L,∃ R : AtomRealization (S a), T[f.val]=(⟨a,R⟩ : AtomChoice S) ∧
      ∀ r∈R.footprint a,r∉backupBarrier B.paid a M := by
  let F := fun f : Fin T.length => T[f.val]
  have charge := real_backup_barrier_sum T B a L w K H C D rank global guest degree
    p q p0 q0 one₁ one₂ one₃ two
  obtain ⟨f,hf,legal⟩ :=
    choose_unblocked_backup (atomChoiceHypergraph T) (backupBarrier B.paid a M) L w pos mass
      (by grind)
  have E := isJob f hf
  change (F f).1=a at E
  change ∃ k∈L,∃ R : AtomRealization (S a),F k=⟨a,R⟩ ∧ ∀ r∈R.footprint a,r∉backupBarrier B.paid a M
  change ∀ r∈(F f).2.footprint (F f).1,r∉backupBarrier B.paid a M at legal
  generalize eq : F f = picked at E legal
  obtain ⟨b,R⟩ := picked
  change b=a at E
  subst b
  exact ⟨f,hf,R,eq,legal⟩

end BHPT.AtomPrep
