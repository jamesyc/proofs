module
public import BHPT.SmallCoreLedger
public import Init.Data.List.Sort.Lemmas

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected

structure Ranked (v : Fin k→Nat) where
  order : Fin k→Fin k
  rank : Fin k→Fin k
  inverse : ∀ x,order (rank x)=x
  reversed : ∀ x,rank (order x)=x
  increasing : ∀ i j,i≤j→v (order i)≤v (order j)

open Classical in
/-- Rank any finite list of donated cell weights in place, preserving
the original cell's distinct index even when weights tie. -/
theorem rank_cells (v : Fin k→Nat) : Nonempty (Ranked v) := by
  let cmp := fun x y => decide (v x≤v y)
  let L := (List.finRange k).mergeSort cmp
  have perm : L.Perm (List.finRange k) := List.mergeSort_perm _ _
  have length : L.length=k := by simpa using perm.length_eq
  let order (i : Fin k) := L.get (Fin.cast length.symm i)
  have dn := perm.nodup_iff.mpr (List.nodup_finRange k)
  have idx : ∀ x : Fin k,∃ i : Fin k,order i=x := by
    intro x
    obtain ⟨i,eq⟩ := List.get_of_mem (perm.mem_iff.mpr (List.mem_finRange x))
    exact ⟨Fin.cast length i,eq⟩
  let rank (x : Fin k) := Classical.choose (idx x)
  have get (x : Fin k) : order (rank x)=x := Classical.choose_spec (idx x)
  have inj (i j : Fin k) (h : order i=order j) : i=j :=
    Fin.ext (dn.eq_of_getElem_eq (show i.val<L.length from length.symm ▸ i.isLt)
      (show j.val<L.length from length.symm ▸ j.isLt) h)
  refine ⟨⟨order,rank,get,fun j => inj _ _ (get (order j)),?_⟩⟩
  intro i j ij
  by_cases same : i=j
  · subst j
    exact Nat.le_refl _
  have all : L.Pairwise (fun i j => v i≤v j) := by
    have t := List.pairwise_mergeSort (le:=cmp)
      (fun i j k a b => decide_eq_true (Nat.le_trans (of_decide_eq_true a) (of_decide_eq_true b)))
      (fun i j => by
        show (decide (v i≤v j) || decide (v j≤v i))=true
        rcases Nat.le_total (v i) (v j) with h|h <;> simp [h])
      (List.finRange k)
    simpa only [cmp,decide_eq_true_eq] using t
  exact all.rel_getElem_of_lt (show i.val<L.length from length.symm ▸ i.isLt)
    (show j.val<L.length from length.symm ▸ j.isLt)
    (Nat.lt_of_le_of_ne (Fin.le_def.mp ij) (fun h => same (Fin.ext h)))

structure Relabel (k : Nat) where
  to : Fin k→Fin k
  back : Fin k→Fin k
  leftInv : ∀ x,back (to x)=x
  rightInv : ∀ x,to (back x)=x

namespace Relabel

def opposite {a b : Fin k→Nat} (A : Ranked a) (B : Ranked b) : Relabel k where
  to := fun x => B.order (Fin.rev (A.rank x))
  back := fun x => A.order (Fin.rev (B.rank x))
  leftInv := fun x => by simp only [B.reversed,Fin.rev_rev,A.inverse]
  rightInv := fun x => by simp only [A.reversed,Fin.rev_rev,B.inverse]

theorem opposite_width {a b : Fin k→Nat} (A : Ranked a) (B : Ranked b) (e : Nat)
    (aSpan : ∀ i j,a i≤a j+e) (bSpan : ∀ i j,b i≤b j+e) :
    ∀ i j,a i+b ((opposite A B).to i)≤a j+b ((opposite A B).to j)+e := by
  intro i j
  change a i+b (B.order (Fin.rev (A.rank i)))≤a j+b (B.order (Fin.rev (A.rank j)))+e
  have aa := aSpan i j
  have bb := bSpan (B.order (Fin.rev (A.rank i))) (B.order (Fin.rev (A.rank j)))
  rcases Fin.le_total (A.rank i) (A.rank j) with h|h
  · have a := A.increasing _ _ h
    rw [A.inverse,A.inverse] at a
    omega
  · have b := B.increasing _ _ (Fin.rev_le_rev.mpr h)
    omega

theorem series_eq (E : Relabel k) (w : Fin k→Nat) :
    Series (fun i => w (E.to i))=Series w := by
  let Z := List.finRange k
  have inj (a b : Fin k) (e : E.to a=E.to b) : a=b := by
    have q := congrArg E.back e
    simpa only [E.leftInv] using q
  have nd : (Z.map E.to).Nodup :=
    List.Pairwise.map _ (fun a b no e => no (inj a b e)) (List.nodup_finRange _)
  have perm : (Z.map E.to).Perm Z := by
    apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange _)).mpr
    intro x
    exact ⟨fun _ => List.mem_finRange _,fun _ => List.mem_map.mpr
      ⟨E.back x,List.mem_finRange _,E.rightInv x⟩⟩
  have bill := (perm.map w).sum_nat
  simpa only [Z,Series,List.finRange,List.map_map,List.map_ofFn,Function.comp_def] using bill

end Relabel

/-- Opposite-order relabeling of the whole original cell rows keeps a
single uniform span across arbitrarily many guests. Thus the m-sized
local overshoots never add back guest to guest. -/
theorem balance_cumulative (rows : Fin g→Fin k→Nat) (initial : Fin k→Nat) (e : Nat)
    (span : ∀ i j,initial i≤initial j+e) (rowSpan : ∀ r i j,rows r i≤rows r j+e) :
    ∃ ρ : Fin g→Relabel k,∀ i j,
       initial i+Series (fun s => rows s ((ρ s).to i))≤
       initial j+Series (fun s => rows s ((ρ s).to j))+e := by
  induction g generalizing initial with
  | zero =>
    exact ⟨fun i => Fin.elim0 i,by simpa [series_zero] using span⟩
  | succ g ih =>
    obtain ⟨a⟩ := rank_cells initial
    obtain ⟨b⟩ := rank_cells (rows 0)
    let E := Relabel.opposite a b
    let next (i : Fin k) := initial i+rows 0 (E.to i)
    have h : ∀ i j,next i≤next j+e := Relabel.opposite_width a b e span (rowSpan 0)
    obtain ⟨R,balanced⟩ := ih (fun r : Fin g => rows r.succ) next h (fun r => rowSpan r.succ)
    refine ⟨Fin.cases E R,?_⟩
    intro i j
    rw [series_succ,series_succ]
    simp only [Fin.cases_zero,Fin.cases_succ]
    have z := balanced i j
    unfold next at z
    omega

end BHPT.SmallCore.ExceptionalSelected
