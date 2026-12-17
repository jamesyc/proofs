module
public import BHPT.AtomBulkFinishRows
public import BHPT.AtomBulkFinishJoin

@[expose] public section

namespace BHPT.AtomPrep
open Coins Nibble Binary
variable {v g j M K : Nat} {S : Fin j → AtomTemplate v g}
    {T U : List (AtomChoice S)} {A : State (atomChoiceHypergraph T)}

theorem BulkReceipt.repairedDeficit (R : BulkReceipt T U A M) (i : AtomDeficit v g) :
    count R.repair.paid (fun t => atomDeficitMask S i t.1) ≤ M := by
  have eq := R.repair.job_roster (atomDeficitMask S i)
  have rev : ((uncoveredAtomJobs T A).reverse++[]).Perm (uncoveredAtomJobs T A) := by
    simpa only [List.append_nil] using List.reverse_perm (uncoveredAtomJobs T A)
  rw [eq]
  unfold count
  rw [(rev.filter (atomDeficitMask S i)).length_eq]
  cases i with
  | inl i => exact R.byGuest i
  | inr x => exact R.byAnchor x

theorem BulkReceipt.repairedEdgeDegree (R : BulkReceipt T U A M) {D μ : Rat}
    (plan : BulkReserve T U K D μ) (x : Fin v) :
    count (backupEdges R.repair.paid) (fun e => backupTouches e x) ≤ (K+3)*M := by
  have h := backup_degree_credit R.repair.paid K x (fun t ht => plan.degree t (R.fromReserve ht) x)
  have q := Nat.add_le_add (Nat.mul_le_mul_left (K+1) (R.repair.hostCap x))
    (Nat.mul_le_mul_left 2 (R.repairedDeficit (.inr x)))
  have eq : (K+3)*M = (K+1)*M+2*M := Nat.add_mul (K+1) 2 M
  rw [eq]
  exact Nat.le_trans h q

private theorem box_by_filtered_list {α : Type} (L R : List α) (nd : L.Nodup)
    (f : α → Rat) (C : Rat) (C0 : 0≤C)
    (bound : ∀ x∈L,Box (f x) C) (support : ∀ x∈L,f x≠0→x∈R) :
    Box (L.map f).sum ((R.length:Rat)*C) := by
  let p := fun x => decide (f x ≠ 0)
  have le := List.Nodup.length_le_of_subset (nd.filter p) (l₂ := R)
    (fun {x} hx => support x (List.mem_filter.mp hx).1 (of_decide_eq_true (List.mem_filter.mp hx).2))
  have b := sum_box (L.filter p) f (fun _ => C)
    (fun x h => bound x (List.mem_filter.mp h).1)
  rw [rat_sum_const,sum_filter_as_ite] at b
  have eq : (fun x => if p x then f x else 0) = f := by
    funext x
    by_cases h : f x=0 <;> simp [p,h]
  rw [eq] at b
  exact b.weaken (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le) C0)

private theorem charge_list {α β : Type} (L : List α) (f : α → Rat) (r : α → List β)
    (C : Rat) (h : ∀ x,Box (f x) (((r x).length:Rat)*C)) :
    Box (L.map f).sum (((L.flatMap r).length:Rat)*C) := by
  induction L with
  | nil =>
    simp only [List.map_nil,List.sum_nil,List.flatMap_nil,List.length_nil,Rat.natCast_ofNat,Rat.zero_mul]
    constructor <;> decide
  | cons x L ih =>
    rw [List.flatMap_cons,List.length_append,Rat.natCast_add,Rat.add_mul,List.map_cons,List.sum_cons]
    exact (h x).add ih

private theorem slot_charge (L : List (Fin g × Fin v)) (nd : L.Nodup)
    (mark : BulkMark S) (w : Fin g → Fin v → Rat) (C : Rat) (C0 : 0≤C)
    (b : ∀ z∈L,Box (w z.1 z.2) C) (P : List (AtomChoice S)) (keep : Fin g × Fin v → Bool)
    (covers : ∀ z∈L,keep z=true) :
    Box ((slotWatch L nd mark w).cost P) (((P.flatMap AtomChoice.slots).filter keep).length*C) := by
  have e : (P.flatMap AtomChoice.slots).filter keep =
      P.flatMap (fun t => t.slots.filter keep) := by
    induction P with
    | nil => rfl
    | cons x P ih => rw [List.flatMap_cons,List.filter_append,ih,List.flatMap_cons]
  rw [e]
  apply charge_list
  intro t
  rw [slotWatch_perTuple]
  refine box_by_filtered_list L _ nd _ C C0 ?_ ?_
  · intro z hz
    unfold markedSlot
    split
    · rw [Rat.mul_one]; exact b z hz
    · rw [Rat.mul_zero]; constructor <;> grind
  · intro z hz nonzero
    refine List.mem_filter.mpr ⟨?_,covers z hz⟩
    by_cases hit : tupleMark mark z.1 z.2 t
    · exact tupleMark_slot hit
    · exact False.elim (nonzero (by rw [markedSlot,ite_eq_right hit,Rat.mul_zero]))

private theorem slot_guest_length (P : List (AtomChoice S)) (i : Fin g) :
    ((P.flatMap AtomChoice.slots).filter (fun z => decide (z.1=i))).length =
    (backupGuestTips P i).length := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    unfold backupGuestTips at ih ⊢
    rw [List.flatMap_cons,List.filter_append,List.length_append,ih,List.filter_cons]
    simp only [AtomChoice.slots,List.filter_map,Function.comp_def,List.length_map]
    by_cases h : (S t.1).guest=i <;> simp [h]

private theorem slot_host_length (P : List (AtomChoice S)) (y : Fin v) :
    ((P.flatMap AtomChoice.slots).filter (fun z => decide (z.2=y))).length =
    load (backupPlaced P) id y := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    unfold load backupPlaced at ih ⊢
    rw [List.flatMap_cons,List.filter_append,List.length_append,ih]
    simp only [AtomChoice.slots,List.filter_map,Function.comp_def,List.length_map,
      List.flatMap_cons,id_eq,count,List.filter_append,List.length_append]

theorem BulkReceipt.repairRow (R : BulkReceipt T U A M)
    (rank : ∀ a,(S a).free≤K) (L : List (Fin g × Fin v)) (nd : L.Nodup)
    (mark : BulkMark S) (w : Fin g → Fin v → Rat) (C : Rat) (C0 : 0≤C)
    (b : ∀ z∈L,Box (w z.1 z.2) C) (i : Fin g) (row : ∀ z∈L,z.1=i) :
    Box ((slotWatch L nd mark w).cost R.repair.paid) (((M*K:Nat):Rat)*C) := by
  have h := slot_charge L nd mark w C C0 b R.repair.paid (fun z => decide (z.1=i))
    (fun z hz => decide_eq_true (row z hz))
  rw [slot_guest_length] at h
  have le := Nat.le_trans (backup_guest_tip_limit R.repair.paid i K rank)
    (Nat.mul_le_mul_right K (R.repairedDeficit (.inl i)))
  exact h.weaken (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le) C0)

theorem BulkReceipt.repairColumn (R : BulkReceipt T U A M)
    (L : List (Fin g × Fin v)) (nd : L.Nodup)
    (mark : BulkMark S) (w : Fin g → Fin v → Rat) (C : Rat) (C0 : 0≤C)
    (b : ∀ z∈L,Box (w z.1 z.2) C) (y : Fin v) (col : ∀ z∈L,z.2=y) :
    Box ((slotWatch L nd mark w).cost R.repair.paid) ((M:Rat)*C) := by
  have h := slot_charge L nd mark w C C0 b R.repair.paid (fun z => decide (z.2=y))
    (fun z hz => decide_eq_true (col z hz))
  rw [slot_host_length] at h
  exact h.weaken (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (R.repair.hostCap y)) C0)

theorem BulkReceipt.repairStar (R : BulkReceipt T U A M) {D μ : Rat}
    (plan : BulkReserve T U K D μ) (L : List (Edge v)) (nd : L.Nodup)
    (w : Edge v → Rat) (C : Rat) (C0 : 0≤C)
    (b : ∀ z∈L,Box (w z) C) (x : Fin v) (star : ∀ e∈L,backupTouches e x=true) :
    Box ((edgeWatch S L nd w).cost R.repair.paid) ((((K+3)*M:Nat):Rat)*C) := by
  let r (t : AtomChoice S) := t.edges.filter (fun e => backupTouches e x)
  have eq (P : List (AtomChoice S)) : P.flatMap r =
      (backupEdges P).filter (fun e => backupTouches e x) := by
    induction P with
    | nil => rfl
    | cons t P ih =>
      unfold backupEdges at ih ⊢
      rw [List.flatMap_cons,ih,List.flatMap_cons,List.filter_append]
  have le : (R.repair.paid.flatMap r).length ≤ (K+3)*M := by
    rw [eq]
    exact R.repairedEdgeDegree plan x
  apply Box.weaken _ (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le) C0)
  apply charge_list
  intro t
  rw [edgeWatch_perTuple]
  refine box_by_filtered_list L _ nd _ C C0 ?_ ?_
  · intro e he
    split
    · exact b e he
    · constructor <;> grind
  · intro e he nz
    exact List.mem_filter.mpr ⟨Classical.byContradiction (fun no => nz (ite_eq_right no)),star e he⟩

end BHPT.AtomPrep
