module
public import BHPT.SmallCoreExceptionalCellBalance

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected

private theorem triple_profile (w : Fin 3→Nat) {i j : Fin 3} (neq : i≠j) :
    ∃ k : Fin 3,Series w=w i+w j+w k := by
  have a := i.isLt
  have b := j.isLt
  have ne : i.val≠j.val := fun h => neq (Fin.ext h)
  let k : Fin 3 := ⟨3-(i.val+j.val),by omega⟩
  have same : k.val=3-(i.val+j.val) := rfl
  have ik : i≠k := fun h => by have e := congrArg Fin.val h; omega
  have jk : j≠k := fun h => by have e := congrArg Fin.val h; omega
  have nd : ([i,j,k] : List (Fin 3)).Nodup := by simp [neq,ik,jk]
  have p : ([i,j,k] : List (Fin 3)).Perm (List.finRange 3) := by
    apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange 3)).mpr
    intro x
    constructor
    · exact fun _ => List.mem_finRange _
    · intro _
      have f := x.isLt
      have z : x.val=i.val∨x.val=j.val∨x.val=k.val := by omega
      rcases z with h|h|h
      · exact List.mem_cons.mpr (.inl (Fin.ext h))
      · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl (Fin.ext h)))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr (Fin.ext h)))
  have upto := (p.map w).sum_nat
  exact ⟨k,by simpa [Series,List.finRange,Nat.add_assoc] using upto.symm⟩

theorem two_cell_mass (w : Fin 3→Nat) (m : Nat) (span : ∀ a b,w a≤w b+9*m)
    (mass : Series w≤10009*m) {i j : Fin 3} (ne : i≠j) : w i+w j≤6800*m := by
  obtain ⟨k,eq⟩ := triple_profile w ne
  have qi := span i k
  have qj := span j k
  omega

private theorem relabel_load {g k : Nat} (w : Fin g→Nat) (alloc : Fin g→Fin k)
    (E : Relabel k) (i : Fin k) :
    binLoad w (fun u => E.back (alloc u)) i = binLoad w alloc (E.to i) := by
  unfold binLoad
  congr 1
  funext u
  have h : E.back (alloc u)=i ↔ alloc u=E.to i := by
    constructor
    · intro z
      have e := congrArg E.to z
      simpa only [E.rightInv] using e
    · intro z
      rw [z,E.leftInv]
  simp only [h]

/-- All selected original sites are assigned to one of three cells.
Each guest keeps exactly its old weight and two-cell budget, and a
single 9m span holds across the whole heavy or light subfamily.
Run separately on the two actual classes as in Mixed §4. -/
theorem balanced_three_roster {d : Fin g→Nat}
    (w : (i : Fin g)→Fin (d i)→Nat) (m : Nat)
    (each : ∀ i u,w i u≤9*m) (total : ∀ i,Series (w i)≤10009*m) :
    ∃ cells : (i : Fin g)→Fin (d i)→Fin 3,
      (∀ i,Series (binLoad (w i) (cells i))=Series (w i)) ∧
      (∀ i a b,a≠b→binLoad (w i) (cells i) a+binLoad (w i) (cells i) b≤6800*m) ∧
      ∀ a b,Series (fun i => binLoad (w i) (cells i) a)≤
        Series (fun i => binLoad (w i) (cells i) b)+9*m := by
  let raw (i : Fin g) : Fin (d i)→Fin 3 := allocate (w i)
  let amount (i : Fin g) := binLoad (w i) (raw i)
  have span (i : Fin g) : ∀ a b,amount i a≤amount i b+9*m := allocate_span (w i) (each i)
  obtain ⟨R,bal⟩ := balance_cumulative amount (fun _ => 0) (9*m) (by simp) span
  let cells (i : Fin g) (u : Fin (d i)) := (R i).back (raw i u)
  have h (i : Fin g) (j : Fin 3) : binLoad (w i) (cells i) j=amount i ((R i).to j) :=
    relabel_load (w i) (raw i) (R i) j
  refine ⟨cells,fun i => sum_binLoad (w i) (cells i),?_,?_⟩
  · intro i a b ne
    apply two_cell_mass (binLoad (w i) (cells i)) m
    · intro x y
      rw [h,h]
      exact span i _ _
    · rw [sum_binLoad]
      exact total i
    · exact ne
  · intro a b
    simpa only [h,Nat.zero_add] using bal a b

end BHPT.SmallCore.ExceptionalSelected
