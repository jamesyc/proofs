module
public import BHPT.PathCaseBForecast
public import BHPT.PathCaseMaskTrim
public import BHPT.DegreeLedger

@[expose] public section

/-! Deterministic Stage-A trimming with variable target row sizes.
No conditioning on favorable exact row totals or column restorations. -/
namespace BHPT.PathCase
open BHPT.SmallCore
variable {v g : Nat}

structure AMaskTrim (src : Fin g→Fin v→Bool) (goal : Fin g→Nat)
    (rowCap colCap : Nat) where
  live : Fin g→Fin v→Bool
  exact : ∀ i,(List.finRange v).countP (live i)=goal i
  only : ∀ i x,live i x=true→src i x=true
  row : ∀ i,edits (List.finRange v) (src i) (live i)≤rowCap
  col : ∀ x,edits (List.finRange g) (fun i => src i x) (fun i => live i x)≤colCap

theorem AMaskTrim.choose (src : Fin g→Fin v→Bool) (goal : Fin g→Nat)
    (minStock rowCap colCap : Nat)
    (low : ∀ i,minStock≤goal i)
    (stock : ∀ i,goal i≤(List.finRange v).countP (src i))
    (excess : ∀ i,(List.finRange v).countP (src i)≤goal i+rowCap)
    (money : g*rowCap<(minStock+1)*colCap) : Nonempty (AMaskTrim src goal rowCap colCap) := by
  let S (i : Fin g) := (List.finRange v).filter (src i)
  let mk (i : Fin g) : TrimJob v := ⟨S i,(List.nodup_finRange v).filter _,goal i,
    (List.countP_eq_length_filter ▸ stock i)⟩
  let W := List.ofFn mk
  have bound : (W.map TrimJob.spend).sum≤g*rowCap := by
    have h := DegreeLedger.sum_map_le W TrimJob.spend (fun _ => rowCap) (fun a ha => by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      have e := excess i
      rw [List.countP_eq_length_filter] at e
      change (S i).length-goal i≤rowCap
      change (S i).length≤goal i+rowCap at e
      omega)
    rw [DegreeLedger.sum_map_const,List.length_ofFn,Nat.mul_comm] at h
    exact h
  have slack : ∀ J∈W,J.spend+minStock≤J.stock.length := by
    intro J hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    have e := stock i
    rw [List.countP_eq_length_filter] at e
    have u := low i
    change (S i).length-goal i+minStock≤(S i).length
    change goal i≤(S i).length at e
    omega
  obtain ⟨D,⟨batch⟩,cap⟩ := TrimBatch.choose W [] colCap minStock
    (by simpa using Nat.lt_of_le_of_lt bound money) (fun x => by simp [column]) slack
  have len : W.length=g := List.length_ofFn
  let R (i : Fin g) : (mk i).Cut := by
    let k : Fin W.length := Fin.cast len.symm i
    have ev : W.get k = mk i := by simp [W,k]
    exact ev ▸ batch.row k
  have bill : ((List.ofFn fun i => (R i).deleted).flatten).Perm D := by
    have e : (List.ofFn fun i => (R i).deleted) =
        (List.ofFn fun j => (batch.row j).deleted) := by
      apply List.ext_getElem
      · simp [len]
      · intro i a b
        simp only [List.getElem_ofFn]
        have e : Fin.cast len.symm (⟨i,by simpa using a⟩ : Fin g) =
            (⟨i,by simpa using b⟩ : Fin W.length) := Fin.ext rfl
        unfold R
        dsimp only
        have drop {K K' : TrimJob v} (h : K=K') (C : K.Cut) :
            (h ▸ C : K'.Cut).deleted=C.deleted := by cases h; rfl
        rw [drop]
        congr
    rw [e]
    exact batch.exact_column_ledger
  let live i x := ((R i).remaining).contains x
  have rl (i : Fin g) (x : Fin v) :
      live i x=true ↔ src i x=true ∧ x∉(R i).deleted := by
    change ((R i).remaining).contains x=true ↔ _
    rw [List.contains_iff_mem,TrimJob.Cut.remaining_mem]
    simp [S,mk]
  refine ⟨⟨live,?_,fun i x h => ((rl i x).mp h).1,?_,?_⟩⟩
  · intro i
    rw [List.countP_eq_length_filter,show goal i=(R i).remaining.length from (R i).remaining_length.symm]
    exact Nat.le_antisymm
      (List.Nodup.length_le_of_subset ((List.nodup_finRange v).filter _) (fun x hx =>
        (List.contains_iff_mem.mp (List.mem_filter.mp hx).2)))
      ((Hall.without_nodup (mk i).nd).length_le_of_subset (fun x hx =>
        List.mem_filter.mpr ⟨List.mem_finRange _,List.contains_iff_mem.mpr hx⟩))
  · intro i
    refine Nat.le_trans (edits_charge (List.nodup_finRange v) _ _
      (V:=(R i).deleted) ?_) ?_
    · intro x _ h
      apply Classical.byContradiction
      intro nx
      exact h (Bool.eq_iff_iff.mpr (by simp [rl i x,nx]))
    · rw [(R i).exact]
      have e := excess i
      rw [List.countP_eq_length_filter] at e
      change (S i).length-goal i≤rowCap
      change (S i).length≤goal i+rowCap at e
      omega
  · intro x
    have e : edits (List.finRange g) (fun i => src i x) (fun i => live i x) ≤
        (List.finRange g).countP (fun i => ((R i).deleted).contains x) := by
      unfold edits
      simp only [List.countP_eq_length_filter]
      refine List.Nodup.length_le_of_subset ((List.nodup_finRange g).filter _) ?_
      intro i hi
      obtain ⟨mi,hi⟩ := List.mem_filter.mp hi
      refine List.mem_filter.mpr ⟨mi,List.contains_iff_mem.mpr ?_⟩
      apply Classical.byContradiction
      intro nx
      have eq := Bool.eq_iff_iff.mpr (by simp [rl i x,nx] : src i x=true ↔ live i x=true)
      simp [eq] at hi
    have bill' : (List.ofFn fun i => (R i).deleted).flatten.countP (· == x)≤colCap := by
      rw [bill.countP_eq]
      simpa [column] using cap x
    have m : ((List.finRange g).map fun i => ((R i).deleted).countP (· ==x)).sum=
        (List.ofFn fun i => (R i).deleted).flatten.countP (· ==x) := by
      simp [List.countP_flatten,List.finRange,List.map_ofFn,Function.comp_def]
    have k : ∀ T : List (Fin g),T.countP (fun i => ((R i).deleted).contains x)≤
        (T.map fun i => ((R i).deleted).countP (· ==x)).sum := by
      intro T
      induction T with
      | nil => simp
      | cons i T ih =>
        by_cases xh : x∈(R i).deleted
        · have pos : 0<((R i).deleted).countP (· ==x) := by
            rw [List.countP_pos_iff]
            exact ⟨x,xh,by simp⟩
          simp only [List.countP_cons,List.contains_iff_mem.mpr xh,ite_true,List.map_cons,List.sum_cons]
          omega
        · have no : ((R i).deleted).contains x=false := Bool.eq_false_iff.mpr
            (fun z => xh (List.contains_iff_mem.mp z))
          simp only [List.countP_cons,no,Bool.false_eq_true,ite_false,Nat.add_zero,List.map_cons,List.sum_cons]
          omega
    have h := k (List.finRange g)
    rw [m] at h
    omega

end BHPT.PathCase
