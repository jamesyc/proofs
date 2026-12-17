module
public import BHPT.AtomBackupWeights

@[expose] public section

namespace BHPT.AtomPrep

open Coins Nibble Binary
variable {v g j : Nat} {S : Fin j→AtomTemplate v g}

def backupPlaced (P : List (AtomChoice S)) : List (Fin v) :=
  P.flatMap fun a => a.2.slots

def backupGuestTips (P : List (AtomChoice S)) (i : Fin g) : List (Fin v) :=
  (P.filter fun a => decide ((S a.1).guest=i)).flatMap fun a => a.2.slots

def backupEdges (P : List (AtomChoice S)) : List (Edge v) :=
  P.flatMap AtomChoice.edges

def backupHot (P : List (AtomChoice S)) (M : Nat) : List (Fin v) :=
  (List.finRange v).filter fun z => decide (M≤load (backupPlaced P) id z)

def backupFixed (a : Fin j) : List (Fin v) :=
  (List.finRange (S a).fixed).map (S a).anchor

def backupTouches (e : Edge v) (z : Fin v) : Bool :=
  decide (e.low=z ∨ e.high=z)

def backupAnchored (P : List (AtomChoice S)) (a : Fin j) : List (Edge v) :=
  (backupEdges P).filter fun e => (backupFixed (S := S) a).any (backupTouches e)

def backupOther (P : List (AtomChoice S)) (a : Fin j) : List (Edge v) :=
  (backupEdges P).filter fun e => !((backupFixed (S := S) a).any (backupTouches e))

theorem backup_placed_limit (P : List (AtomChoice S)) (K : Nat) (rank : ∀ a,(S a).free≤K) :
    (backupPlaced P).length≤P.length*K :=
  flatMap_length_bound P _ K (fun a _ => by
    simpa only [AtomRealization.slots,List.length_map,List.length_finRange] using rank a.1)

theorem backup_hot_limit (P : List (AtomChoice S)) (K M L : Nat)
    (rank : ∀ a,(S a).free≤K) (mass : P.length*K<M*(L+1)) :
    (backupHot P M).length≤L :=
  heavy_load_count (backupPlaced P) id (List.finRange v) (List.nodup_finRange v) M L
    (Nat.lt_of_le_of_lt (backup_placed_limit P K rank) mass)

theorem backup_guest_tip_limit (P : List (AtomChoice S)) (i : Fin g) (K : Nat)
    (rank : ∀ a,(S a).free≤K) :
    (backupGuestTips P i).length≤count P (fun a => decide ((S a.1).guest=i))*K :=
  flatMap_length_bound _ _ K (fun a _ => by
    simpa only [AtomRealization.slots,List.length_map,List.length_finRange] using rank a.1)

theorem backup_paid_edge_limit (P : List (AtomChoice S)) (K : Nat) (rank : ∀ a,(S a).free≤K) :
    (backupEdges P).length≤P.length*(K+1) :=
  flatMap_length_bound P _ (K+1) (fun a _ => by
    simp only [AtomChoice.edges,AtomRealization.edges,List.length_map]
    exact Nat.le_trans (S a.1).edgeBound (Nat.succ_le_succ (rank a.1)))

private theorem close_count_bound (E : List (Edge v)) (B : List (Fin v)) (D : Nat)
    (cap : ∀ x∈B,count E (fun e => backupTouches e x)≤D) :
    count E (fun e => B.any (backupTouches e))≤B.length*D := by
  induction B with
  | nil => simp [count]
  | cons x B ih =>
    have a := cap x (List.mem_cons_self ..)
    have b := ih (fun y hy => cap y (List.mem_cons_of_mem _ hy))
    have c := AtomPrep.countp_list_or E (fun e => backupTouches e x) (fun e => B.any (backupTouches e))
    simp only [List.countP_eq_length_filter] at c
    change count E (fun e => backupTouches e x || B.any (backupTouches e))≤
      count E (fun e => backupTouches e x)+count E (fun e => B.any (backupTouches e)) at c
    simp only [List.any_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem backup_anchored_edge_limit (P : List (AtomChoice S)) (a : Fin j) (D : Nat)
    (cap : ∀ x∈backupFixed (S := S) a,count (backupEdges P) (fun e => backupTouches e x)≤D) :
    (backupAnchored P a).length≤(S a).fixed*D := by
  simpa only [backupAnchored,backupFixed,List.length_map,List.length_finRange,count] using
    close_count_bound (backupEdges P) (backupFixed (S := S) a) D cap

theorem backup_other_edge_limit (P : List (AtomChoice S)) (a : Fin j) (K : Nat)
    (rank : ∀ a,(S a).free≤K) :
    (backupOther P a).length≤P.length*(K+1) :=
  Nat.le_trans (List.length_filter_le ..) (backup_paid_edge_limit P K rank)

def backupBarrier (P : List (AtomChoice S)) (a : Fin j) (M : Nat) :
    List (Fin (AtomResourceCount j v g)) :=
  (((backupHot P M).map (freeSlotToken j (S a).guest)++
    (backupGuestTips P (S a).guest).map (freeSlotToken j (S a).guest))++
    (backupAnchored P a).map (physicalToken j))++(backupOther P a).map (physicalToken j)

theorem backup_barrier_covers_edges (P : List (AtomChoice S)) (a : Fin j) (M : Nat)
    {e : Edge v} (paid : e∈backupEdges P) : physicalToken j e∈backupBarrier P a M := by
  by_cases b : (backupFixed (S := S) a).any (backupTouches e)=true
  · have E : e∈backupAnchored P a := List.mem_filter.mpr ⟨paid,b⟩
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨e,E,rfl⟩))
  · have C : e∈backupOther P a := List.mem_filter.mpr ⟨paid,by simp [b]⟩
    exact List.mem_append_right _ (List.mem_map.mpr ⟨e,C,rfl⟩)

theorem backup_barrier_covers_slot (P : List (AtomChoice S)) (a : Fin j) (M : Nat)
    {z : Fin v} (hz : z∈backupGuestTips P (S a).guest) :
    freeSlotToken j (S a).guest z∈backupBarrier P a M :=
  List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨z,hz,rfl⟩)))

theorem backup_barrier_covers_hot (P : List (AtomChoice S)) (a : Fin j) (M : Nat)
    {z : Fin v} (hz : z∈backupHot P M) :
    freeSlotToken j (S a).guest z∈backupBarrier P a M :=
  List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_map.mpr ⟨z,hz,rfl⟩)))

private theorem one_per_atom_host {S : AtomTemplate v g} (R : AtomRealization S) (z : Fin v) :
    load R.slots id z≤1 := by
  have cap : ((R.slots.filter fun x => decide (x=z)).length)≤([z] : List (Fin v)).length :=
    List.Nodup.length_le_of_subset (R.slots_distinct.filter _) (fun x hx =>
      List.mem_singleton.mpr (of_decide_eq_true (List.mem_filter.mp hx).2))
  exact cap

theorem backup_step_keeps_host_cap (P : List (AtomChoice S)) (a : Fin j)
    (R : AtomRealization (S a)) (M : Nat)
    (within : ∀ z,load (backupPlaced P) id z≤M)
    (fresh : ∀ r∈R.footprint a,r∉backupBarrier P a M) :
    ∀ z,load (backupPlaced ((⟨a,R⟩ : AtomChoice S)::P)) id z≤M := by
  intro z
  change load (R.slots++backupPlaced P) id z≤M
  unfold load
  rw [count_append]
  by_cases hz : z∈R.slots
  · have L := one_per_atom_host R z
    have F : z∉backupHot P M := fun H => fresh _ (R.slot_in_footprint a hz)
      (backup_barrier_covers_hot P a M H)
    have l : load (backupPlaced P) id z<M := by
      apply Nat.lt_of_not_ge
      intro e
      exact F (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true e⟩)
    change count R.slots _+load (backupPlaced P) id z≤M
    unfold load at L
    omega
  · have z0 : count R.slots (fun x => decide (id x=z))=0 := by
      unfold count
      rw [List.filter_eq_nil_iff.mpr (fun x hx => by
        have e : x≠z := fun u => hz (u ▸ hx)
        simp [e])]
      rfl
    rw [z0,Nat.zero_add]
    exact within z

end BHPT.AtomPrep
