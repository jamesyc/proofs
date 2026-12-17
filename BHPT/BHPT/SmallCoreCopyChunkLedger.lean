module
public import BHPT.SmallCoreCopyChunks

@[expose] public section

/-! Exact first-demand amounts keyed by original partner block IDs.
The concatenated chunks are the literal original copy permutation;
there is no edge-copy overlap between partners. -/
namespace BHPT.SmallCore.BipartiteCopies.Prescribed

def chunkLedger (bill : Fin l→Nat) : List (Fin l)→List α→List (Fin l×List α)
  | [],_ => []
  | i::D,E => (i,E.take (bill i))::chunkLedger bill D (E.drop (bill i))

theorem chunk_ledger_ids (bill : Fin l→Nat) (D : List (Fin l)) (E : List α) :
    (chunkLedger bill D E).map Prod.fst=D := by
  induction D generalizing E with
  | nil => rfl
  | cons i D ih => simp [chunkLedger,ih]

theorem chunk_ledger_exact (bill : Fin l→Nat) (D : List (Fin l)) (E : List α)
    (total : mass D bill=E.length) : ((chunkLedger bill D E).map Prod.snd).flatten=E := by
  induction D generalizing E with
  | nil =>
    have h : E.length=0 := total.symm
    exact (List.length_eq_zero_iff.mp h).symm
  | cons i D ih =>
    have rest : mass D bill=(E.drop (bill i)).length := by
      have s : bill i+mass D bill=E.length := total
      rw [List.length_drop]
      omega
    simp only [chunkLedger,List.map_cons,List.flatten_cons,ih _ rest,List.take_append_drop]

theorem chunk_ledger_live (bill : Fin l→Nat) (D : List (Fin l)) (E : List α)
    (total : mass D bill=E.length) (r : Fin l×List α) (rm : r∈chunkLedger bill D E) :
    r.2.length=bill r.1 ∧ ∃ s,r.2=(E.drop s).take (bill r.1) := by
  induction D generalizing E with
  | nil => simp [chunkLedger] at rm
  | cons i D ih =>
    have sum : bill i+mass D bill=E.length := total
    have rest : mass D bill=(E.drop (bill i)).length := by
      rw [List.length_drop]
      omega
    rcases List.mem_cons.mp rm with first | later
    · cases first
      refine ⟨?_,0,by simp⟩
      rw [List.length_take,Nat.min_eq_left (by omega)]
    · obtain ⟨len,s,same⟩ := ih _ rest later
      exact ⟨len,bill i+s,by simpa only [List.drop_drop] using same⟩

variable {l r p k m : Nat} {G : BipartiteCopies l r p}

def Plain.firstLedger (C : Plain G k) (D : List (Fin m)) (bill : Fin m→Nat) :
    List (Fin m×List (Fin p)) := chunkLedger bill D C.layers.flatten

theorem Plain.firstLedger_exact (C : Plain G k) (D : List (Fin m)) (bill : Fin m→Nat)
    (stock : mass D bill=p) :
    (C.firstLedger D bill).map Prod.fst=D ∧
      (((C.firstLedger D bill).map Prod.snd).flatten).Perm (List.finRange p) := by
  refine ⟨chunk_ledger_ids _ _ _,?_⟩
  have hp : C.layers.flatten.length=p := by
    simpa using C.layer_partition.length_eq
  unfold firstLedger
  rw [chunk_ledger_exact _ _ _ (stock.trans hp.symm)]
  exact C.layer_partition

theorem Plain.firstLedger_degrees (C : Plain G k) (D : List (Fin m)) (bill : Fin m→Nat)
    (stock : mass D bill=p) (floor : Nat) (full : ∀ i,floor≤C.copyCount i)
    {R : Fin m×List (Fin p)} (rm : R∈C.firstLedger D bill) :
    R.2.length=bill R.1 ∧
    (∀ x,(G.restrict R.2).leftDegree x*floor≤bill R.1+2*floor) ∧
    (∀ y,(G.restrict R.2).rightDegree y*floor≤bill R.1+2*floor) := by
  have hp : C.layers.flatten.length=p := by simpa using C.layer_partition.length_eq
  obtain ⟨len,start,addr⟩ := chunk_ledger_live bill D _ (stock.trans hp.symm) R rm
  refine ⟨len,?_⟩
  change R.2=C.chunk start (bill R.1) at addr
  rw [addr]
  exact C.chunk_degrees floor start (bill R.1) full

end BHPT.SmallCore.BipartiteCopies.Prescribed
