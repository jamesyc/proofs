module
public import BHPT.SmallCoreCopyConflict
public import BHPT.SmallCoreGreedyUpper

@[expose] public section

/-! Equitable ordinary colorings of literal multi-edge copies. The
only balancing moves swap a connected two-color copy component. -/
namespace BHPT.SmallCore.BipartiteCopies.Prescribed.Plain
open Coloring

variable {l r p k : Nat} {G : BipartiteCopies l r p} (C : Plain G k)

def toggle (a b z : Fin k) : Fin k := if z=a then b else if z=b then a else z

theorem toggle_a {a b z : Fin k} (ne : a≠b) : toggle a b z=a↔z=b := by
  by_cases za : z=a
  · subst z
    rw [toggle,ite_eq_left rfl]
    exact ⟨fun h => (ne h.symm).elim,fun h => (ne h).elim⟩
  · by_cases zb : z=b
    · rw [toggle,ite_eq_right za,ite_eq_left zb]
      exact ⟨fun _ => zb,fun _ => rfl⟩
    · rw [toggle,ite_eq_right za,ite_eq_right zb]
      exact ⟨fun h => (za h).elim,fun h => (zb h).elim⟩

theorem toggle_b {a b z : Fin k} (ne : a≠b) : toggle a b z=b↔z=a := by
  by_cases za : z=a
  · rw [toggle,ite_eq_left za]
    exact ⟨fun _ => za,fun _ => rfl⟩
  · by_cases zb : z=b
    · rw [toggle,ite_eq_right za,ite_eq_left zb]
      exact ⟨fun h => (ne h).elim,fun h => (za h).elim⟩
    · rw [toggle,ite_eq_right za,ite_eq_right zb]
      exact ⟨fun h => (zb h).elim,fun h => (za h).elim⟩

theorem toggle_fixed_other {a b z j : Fin k} (ja : j≠a) (jb : j≠b) :
    toggle a b z=j↔z=j := by
  by_cases za : z=a
  · rw [toggle,ite_eq_left za,za]
    exact ⟨fun h => (jb h.symm).elim,fun h => (ja h.symm).elim⟩
  · by_cases zb : z=b
    · rw [toggle,ite_eq_right za,ite_eq_left zb,zb]
      exact ⟨fun h => (ja h.symm).elim,fun h => (jb h.symm).elim⟩
    · rw [toggle,ite_eq_right za,ite_eq_right zb]

theorem toggle_invol {a b : Fin k} (ne : a≠b) (z : Fin k) :
    toggle a b (toggle a b z)=z := by
  by_cases za : z=a
  · rw [show toggle a b z=b from (toggle_b ne).mpr za,(toggle_a ne).mpr rfl,za]
  · by_cases zb : z=b
    · rw [show toggle a b z=a from (toggle_a ne).mpr zb,(toggle_b ne).mpr rfl,zb]
    · simp only [toggle,ite_eq_right za,ite_eq_right zb]

noncomputable def paintSwap {a b : Fin k} (ne : a≠b) (e : Fin p) : Plain G k := by
  classical
  let A := component (C.copyConflict a b) e
  let f := fun x => if x∈A then toggle a b (C.color x) else C.color x
  have good (x y : Fin p) (touch : clash (G:=G) x y) (same : f x=f y) :
      C.color x=C.color y := by
    suffices joined : ∀ (x y : Fin p),x∈A → y∉A →
        clash (G:=G) x y → toggle a b (C.color x)=C.color y → C.color x=C.color y by
      by_cases hx : x∈A <;> by_cases hy : y∈A
      · change (if x∈A then _ else _)=(if y∈A then _ else _) at same
        rw [ite_eq_left hx,ite_eq_left hy] at same
        exact (toggle_invol ne (C.color x)).symm.trans
          ((congrArg (toggle a b) same).trans (toggle_invol ne (C.color y)))
      · exact joined x y hx hy touch (by simpa [f,hx,hy] using same)
      · exact (joined y x hy hx (clash_symm touch) (by simpa [f,hx,hy] using same.symm)).symm
      · simpa [f,hx,hy] using same
    intro u v hu hv touches sw
    by_cases ua : C.color u=a
    · have vb : C.color v=b := by simpa [toggle,ua] using sw.symm
      exact False.elim (hv (component_next hu ((C.conflict_adj ne).mpr ⟨.inl ⟨ua,vb⟩,touches⟩)))
    · by_cases ub : C.color u=b
      · have va : C.color v=a := (sw.symm.trans ((toggle_a ne).mpr ub))
        exact False.elim (hv (component_next hu ((C.conflict_adj ne).mpr ⟨.inr ⟨ub,va⟩,touches⟩)))
      · simpa only [toggle,ite_eq_right ua,ite_eq_right ub] using sw
  exact ⟨f,fun x y t q => C.leftOnce x y t (good x y (.inl t) q),
    fun x y t q => C.rightOnce x y t (good x y (.inr t) q)⟩

private theorem filter_in_component (X : List (Fin p)) (xn : X.Nodup) (P : Fin p→Bool) :
    ((List.finRange p).filter (fun x => P x && decide (x∈X))).Perm (X.filter P) := by
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (xn.filter _)).mpr
  intro x
  simp [and_comm]

theorem swap_count {a b : Fin k} (ne : a≠b) (e : Fin p) :
    let X := component (C.copyConflict a b) e
    let A := (bucket X C.color a).length
    let B := (bucket X C.color b).length
    C.copyCount a+B=(C.paintSwap ne e).copyCount a+A ∧
      C.copyCount b+A=(C.paintSwap ne e).copyCount b+B ∧
      ∀ j,j≠a→j≠b→(C.paintSwap ne e).copyCount j=C.copyCount j := by
  classical
  let X := component (C.copyConflict a b) e
  let T := C.paintSwap ne e
  let present (x : Fin p) := decide (x∈X)
  let A := bucket X C.color a
  let B := bucket X C.color b
  have cc (R : Plain G k) (j : Fin k) :
      R.copyCount j=(bucket X R.color j).length+
        ((List.finRange p).filter (fun x => decide (R.color x=j) && !present x)).length := by
    have split := split_count (List.finRange p) (fun x => decide (R.color x=j)) present
    have eq := (filter_in_component X (component_nd _ _) (fun x => decide (R.color x=j))).length_eq
    change _ = (bucket X R.color j).length at eq
    unfold copyCount bucket at *
    rw [eq] at split
    exact split
  have fixed (j : Fin k) :
      ((List.finRange p).filter (fun x => decide (T.color x=j) && !present x)) =
      ((List.finRange p).filter (fun x => decide (C.color x=j) && !present x)) := by
    apply List.filter_congr
    intro x _
    have h : T.color x=if x∈X then toggle a b (C.color x) else C.color x := rfl
    rw [h]
    by_cases hx : x∈X <;> simp [present,hx]
  have a' : bucket X T.color a=B := by
    apply List.filter_congr
    intro x xm
    apply Bool.eq_iff_iff.mpr
    simp only [T,paintSwap,show x∈component (C.copyConflict a b) e from xm,ite_true,
      decide_eq_true_eq,toggle_a ne]
  have b' : bucket X T.color b=A := by
    apply List.filter_congr
    intro x xm
    apply Bool.eq_iff_iff.mpr
    simp only [T,paintSwap,show x∈component (C.copyConflict a b) e from xm,ite_true,
      decide_eq_true_eq,toggle_b ne]
  change C.copyCount a+B.length=T.copyCount a+A.length ∧
    C.copyCount b+A.length=T.copyCount b+B.length ∧
    ∀ j,j≠a→j≠b→T.copyCount j=C.copyCount j
  refine ⟨?_,?_,?_⟩
  · rw [cc C a,cc T a,a',fixed]
    change A.length+_+B.length=B.length+_+A.length
    omega
  · rw [cc C b,cc T b,b',fixed]
    change B.length+_+A.length=A.length+_+B.length
    omega
  · intro j ja jb
    unfold copyCount bucket
    congr 1
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    change (decide ((if x∈X then toggle a b (C.color x) else C.color x)=j)=true) ↔ _
    by_cases hx : x∈X <;> simp [hx,toggle_fixed_other ja jb]

private theorem rep_bucket {a b : Fin k} (j : Fin k) (r : Fin p) :
    let H := C.copyConflict a b
    ((List.finRange p).filter (fun e => decide (componentRep H e=r) && decide (C.color e=j))).Perm
      (if componentRep H r=r then bucket (component H r) C.color j else []) := by
  classical
  let H := C.copyConflict a b
  dsimp only
  change ((List.finRange p).filter (fun e => decide (componentRep H e=r) && decide (C.color e=j))).Perm _
  by_cases hh : componentRep H r=r
  · rw [ite_eq_left hh]
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) ((component_nd _ _).filter _)).mpr
    intro e
    simp [H,component_rep_self_iff,hh]
  · rw [ite_eq_right hh]
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr
    intro e
    simp [component_rep_self_iff,hh]

theorem surplus_copy_component {a b : Fin k} (ne : a≠b) (more : C.copyCount b<C.copyCount a) :
    ∃ e : Fin p, let X := component (C.copyConflict a b) e
      (bucket X C.color a).length=(bucket X C.color b).length+1 := by
  classical
  let H := C.copyConflict a b
  let X := fun e : Fin p => component H e
  let A := bucket (List.finRange p) C.color a
  let B := bucket (List.finRange p) C.color b
  apply Classical.byContradiction
  intro no
  have le (e : Fin p) : ((A.filter (fun x => decide (componentRep H x=e))).length)≤
      ((B.filter (fun x => decide (componentRep H x=e))).length) := by
    dsimp only [A,B,bucket]
    rw [List.filter_filter,List.filter_filter]
    have pa := (C.rep_bucket (a:=a) (b:=b) a e).length_eq
    have pb := (C.rep_bucket (a:=a) (b:=b) b e).length_eq
    change _ = (if componentRep H e=e then (bucket (X e) C.color a) else []).length at pa
    change _ = (if componentRep H e=e then (bucket (X e) C.color b) else []).length at pb
    rw [pa,pb]
    by_cases he : componentRep H e=e
    · rw [ite_eq_left he,ite_eq_left he]
      by_cases empty : (bucket (X e) C.color a).length=0
      · omega
      · obtain ⟨v,vm⟩ := List.exists_mem_of_length_pos (by omega : 0<(bucket (X e) C.color a).length)
        obtain ⟨pos,cols⟩ := List.mem_filter.mp vm
        have shift : X e=X v := component_eq pos
        have ev : e∈X v := shift ▸ (mem_component.mpr (.same _))
        have ec := C.component_alternate ne ev (.inl (of_decide_eq_true cols))
        have limit := (C.component_one_side ne e ec).1
        change (bucket (X e) C.color a).length≤(bucket (X e) C.color b).length+1 at limit
        exact Nat.le_of_not_gt (fun bad => no ⟨e,by change _ = _; change (bucket (X e) C.color a).length=(bucket (X e) C.color b).length+1; omega⟩)
    · simp [he]
  have bounds := DegreeLedger.sum_map_le (List.finRange p) _ _ (fun e _ => le e)
  rw [fiber_total A (componentRep H),fiber_total B (componentRep H)] at bounds
  exact (Nat.not_lt_of_ge bounds) more

end BHPT.SmallCore.BipartiteCopies.Prescribed.Plain
