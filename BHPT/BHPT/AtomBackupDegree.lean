module
public import BHPT.AtomBackupLedger
public import BHPT.AtomTreeTemplate

@[expose] public section

namespace BHPT.AtomPrep

open Coins Nibble Binary
variable {v g j a : Nat} {S : Fin j→AtomTemplate v g}

private theorem real_edge_incident {k : Nat} (f : Edge.Embedding k v) (e : Edge k) (x : Fin v) :
    backupTouches (Edge.map f e) x=true ↔ f.toFun e.low=x ∨ f.toFun e.high=x := by
  unfold Edge.map Edge.ofDistinct backupTouches
  split
  · exact ⟨of_decide_eq_true,decide_eq_true⟩
  · simp [Edge.low,Edge.high,or_comm]

private theorem free_image_in_slots {Q : Tree} {A : List (Fin a×Fin Q.order)}
    {nd : A.Nodup} {small : A.length≤2} {g0 : Fin g} {inPlace : Fin a→Fin v}
    {slots : Fin v→Bool} {edges : Edge v→Bool}
    (R : AtomRealization (atomTemplateOfTree g0 Q A nd small inPlace slots edges))
    (f : Fin Q.order) : R.embedding.toFun (Fin.castAdd a f)∈R.slots :=
  List.mem_map.mpr ⟨f,List.mem_finRange _,rfl⟩

private theorem lift_image_free {Q : Tree} {A : List (Fin a×Fin Q.order)}
    {nd : A.Nodup} {small : A.length≤2} {g0 : Fin g} {inPlace : Fin a→Fin v}
    {slots : Fin v→Bool} {edges : Edge v→Bool}
    (R : AtomRealization (atomTemplateOfTree g0 Q A nd small inPlace slots edges))
    (e : Edge Q.order) (x : Fin v)
    (used : backupTouches (Edge.map R.embedding (Edge.map (freeLocalEmbedding Q.order a) e)) x=true) :
    x∈R.slots := by
  have h := (real_edge_incident R.embedding _ x).mp used
  unfold Edge.map Edge.ofDistinct at h
  split at h <;>
    rcases h with eq|eq <;>
    exact eq ▸ free_image_in_slots R _

theorem tree_backup_degree_credit (guest : Fin g) (Q : Tree) (K : Nat) (k : Q.order≤K)
    (A : List (Fin a×Fin Q.order)) (nd : A.Nodup) (small : A.length≤2) (inPlace : Fin a→Fin v)
    (slotOK : Fin v→Bool) (edgeOK : Edge v→Bool)
    (R : AtomRealization (atomTemplateOfTree guest Q A nd small inPlace slotOK edgeOK)) (x : Fin v) :
    count R.edges (fun e => backupTouches e x)≤
      (if x∈R.slots then K+1 else 0)+
        (if x∈(List.finRange a).map inPlace then 2 else 0) := by
  by_cases H : x∈R.slots
  · have e := (atomTemplateOfTree guest Q A nd small inPlace slotOK edgeOK).edgeBound
    have all : R.edges.length≤K+1 := by
      simp only [AtomRealization.edges,List.length_map]
      exact Nat.le_trans e (Nat.succ_le_succ k)
    have p := List.length_filter_le (p := fun e => backupTouches e x) (l := R.edges)
    rw [ite_eq_left H]
    unfold count
    omega
  · rw [ite_eq_right H,Nat.zero_add]
    let E := Q.graph.edges.map (Edge.map R.embedding ∘ Edge.map (freeLocalEmbedding Q.order a))
    let J := A.map (Edge.map R.embedding ∘ attachmentEdge)
    have cover : R.edges=E++J := by simp only [AtomRealization.edges,atomTemplateOfTree,
      atomTreeGraph,List.map_append,List.map_map,E,J]
    have internal : count E (fun e => backupTouches e x)=0 := by
      unfold count
      rw [List.filter_eq_nil_iff.mpr (fun e he used => by
        obtain ⟨q,_,rfl⟩ := List.mem_map.mp he
        exact H (lift_image_free R q x used))]
      rfl
    rw [cover,count_append,internal,Nat.zero_add]
    by_cases B : x∈(List.finRange a).map inPlace
    · rw [ite_eq_left B]
      have len : J.length=A.length := List.length_map _
      exact Nat.le_trans (List.length_filter_le ..) (len.symm ▸ small)
    · rw [ite_eq_right B]
      unfold count
      rw [List.filter_eq_nil_iff.mpr (fun e he used => by
        obtain ⟨t,_,rfl⟩ := List.mem_map.mp he
        have hit := (real_edge_incident R.embedding (attachmentEdge t) x).mp used
        rcases hit with E1|E2
        · exact H (E1 ▸ free_image_in_slots R t.2)
        · have e := R.attends t.1
          change R.embedding.toFun (Fin.natAdd Q.order t.1)=x at E2
          exact B (List.mem_map.mpr ⟨t.1,List.mem_finRange _,e.symm.trans E2⟩))]
      exact Nat.le_refl _

theorem backup_degree_credit (P : List (AtomChoice S)) (K : Nat) (x : Fin v)
    (rate : ∀ t∈P,count t.2.edges (fun e => backupTouches e x)≤
      (if x∈t.2.slots then K+1 else 0)+(if x∈backupFixed (S := S) t.1 then 2 else 0)) :
    count (backupEdges P) (fun e => backupTouches e x)≤
      (K+1)*load (backupPlaced P) id x+
        2*count P (fun t => decide (x∈backupFixed (S := S) t.1)) := by
  induction P with
  | nil => simp [backupEdges,backupPlaced,load,count]
  | cons t P ih =>
    have b := ih (fun z hz => rate z (List.mem_cons_of_mem _ hz))
    change count (P.flatMap AtomChoice.edges) _≤_ at b
    have a := rate t (List.mem_cons_self ..)
    have takes : (if x∈t.2.slots then K+1 else 0)≤
        (K+1)*load t.2.slots id x := by
      by_cases h : x∈t.2.slots
      · have nz : 0<load t.2.slots id x :=
          List.length_pos_iff_exists_mem.mpr ⟨x,List.mem_filter.mpr ⟨h,by simp⟩⟩
        rw [ite_eq_left h]
        exact Nat.le_mul_of_pos_right _ nz
      · rw [ite_eq_right h]; exact Nat.zero_le _
    unfold backupEdges backupPlaced
    simp only [List.flatMap_cons,count_append,AtomChoice.edges]
    change _≤(K+1)*load (t.2.slots++backupPlaced P) id x+2*count (t::P)
      (fun t => decide (x∈backupFixed (S := S) t.1))
    have L : load (t.2.slots++backupPlaced P) id x=load t.2.slots id x+load (backupPlaced P) id x :=
      count_append _ _ _
    rw [L,cons_count,Nat.mul_add,Nat.mul_add]
    by_cases attach : x∈backupFixed (S := S) t.1 <;>
      simp [attach,Nat.mul_one,Nat.mul_zero] at a ⊢ <;> omega

end BHPT.AtomPrep
