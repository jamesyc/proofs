module
public import BHPT.PathCaseDPairTrim

@[expose] public section

/-! Actual D− trim edits for mixed degrees and all slot/anchor flags.
The two halves of a selected index are the same bit. No artificial
independence is introduced when projecting back to the full host. -/

namespace BHPT.PathCase.DPair
open BHPT.SmallCore

variable {g n : Nat}

def chosen (S : Fin g → List (Fin n)) (a : Address g n) : Bool := decide (a.2∈S a.1)

@[simp] theorem sample_chosen (E : Fin g → List (Fin n)) (ω : Address g n→Bool)
    (a : Address g n) (h : a.2∈E a.1) :
    chosen (sample E ω) a=ω a := by
  rcases a with ⟨i,x⟩
  simp [chosen,sample,h]

namespace Trim

variable {S : Fin g → List (Fin n)} {q r c : Nat} (T : Trim S q r c)

theorem shift_charged (nd : ∀ i,(S i).Nodup) (a : Address g n)
    (h : chosen S a≠T.pickBit a) : a.2∈T.removed a.1 := by
  rw [T.trim_only nd]
    at h
  by_cases j : a.2∈T.removed a.1
  · exact j
  · exact False.elim (h (by simp [chosen,j]))

theorem row_edits (nd : ∀ i,(S i).Nodup) (i : Fin g)
    (W : List (Fin n)) (wd : W.Nodup) :
    edits W (fun x => chosen S (i,x)) (fun x => T.pickBit (i,x))≤r := by
  unfold edits
  rw [List.countP_eq_length_filter]
  have f : (W.filter (fun x => chosen S (i,x) != T.pickBit (i,x))).Nodup := wd.filter _
  refine Nat.le_trans (f.length_le_of_subset (l₂ := T.removed i) ?_) (T.removedSize i)
  intro x h
  exact T.shift_charged nd (i,x) (by simpa using (List.mem_filter.mp h).2)

theorem count_of_members (R : Fin g→List (Fin n)) (x : Fin n) :
    (List.finRange g).countP (fun i => decide (x∈R i))≤column (List.ofFn R).flatten x := by
  unfold column
  rw [List.countP_flatten]
  have h := DegreeLedger.sum_map_le (List.finRange g)
    (fun i => if x∈R i then 1 else 0) (fun i => (R i).countP (· == x)) (by
      intro i _
      split
      · rename_i m
        exact List.countP_pos_iff.mpr ⟨x,m,by simp⟩
      · exact Nat.zero_le _)
  have a : ((List.finRange g).map (fun i => if x∈R i then 1 else 0)).sum =
      (List.finRange g).countP (fun i => decide (x∈R i)) := by
    rw [List.countP_eq_length_filter,←DegreeLedger.count_eq_length_filter]
    simp [DegreeLedger.count]
  have b : ((List.finRange g).map (fun i => (R i).countP (· == x))).sum =
      ((List.ofFn R).map fun e => e.countP (· == x)).sum := by
    simp [List.finRange,List.map_ofFn,Function.comp_def]
  simpa only [a,b] using h

theorem col_edits (nd : ∀ i,(S i).Nodup) (x : Fin n)
    (W : List (Fin g)) (wd : W.Nodup) :
    edits W (fun i => chosen S (i,x)) (fun i => T.pickBit (i,x))≤c := by
  refine Nat.le_trans ?_ (Nat.le_trans (count_of_members T.removed x) (T.columns x))
  unfold edits
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  have f : (W.filter (fun i => chosen S (i,x) != T.pickBit (i,x))).Nodup := wd.filter _
  apply f.length_le_of_subset
  intro i h
  refine List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true ?_⟩
  exact T.shift_charged nd (i,x) (by simpa using (List.mem_filter.mp h).2)

end Trim

namespace Projection

variable (L : SideLayout n)
def site (s : Bool) (x : Fin n) : Fin (hostOrder n) :=
  if s then L.right.toFun x else L.left.toFun x

theorem site_not_o (s : Bool) (x : Fin n) : site L s x≠L.special := by
  cases s
  · exact L.left_active x
  · exact L.right_active x
theorem site_unique {s t : Bool} {x y : Fin n} (e : site L s x=site L t y) :
    s=t ∧ x=y := by
  cases s <;> cases t
  · exact ⟨rfl,L.left.injective e⟩
  · exact False.elim (L.separate x y e)
  · exact False.elim (L.separate y x e.symm)
  · exact ⟨rfl,L.right.injective e⟩

theorem pairSlot_site {I : List (Fin n)} (s : Bool) (x : Fin n) :
    site L s x∈L.pairSlots I ↔ x∈I := by
  unfold SideLayout.pairSlots
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨k,hk,h⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with e|e
    · exact (site_unique L (t:=false) e).2.symm ▸ hk
    · exact (site_unique L (t:=true) e).2.symm ▸ hk
  · intro hx
    exact ⟨x,hx,by cases s <;> simp [site]⟩

theorem remainder_false_at_o {I : List (Fin n)} : L.special∉L.pairSlots I := by
  intro h
  obtain ⟨i,_,a⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with a|a
  · exact L.left_active i a.symm
  · exact L.right_active i a.symm

variable {S : Fin g → List (Fin n)} {q r c : Nat} (T : Trim S q r c)

theorem receipt_availability (free : Fin g → Fin (hostOrder n) → Bool)
    (sub : ∀ i,S i⊆L.eligible (free i)) (i : Fin g) (s : Bool) (x : Fin n) :
    (T.receipt L free sub i).remaining (site L s x) =
      (free i (site L s x) && !T.pickBit (i,x)) := by
  apply Bool.eq_iff_iff.mpr
  rw [SideLayout.DIndexReceipt.after_free]
  simp only [Bool.and_eq_true]
  have h : (T.receipt L free sub i).all=L.pairSlots (T.kept i) := rfl
  rw [h,pairSlot_site]
  simp [Trim.pickBit]

theorem receipt_odd (free : Fin g → Fin (hostOrder n) → Bool)
    (sub : ∀ i,S i⊆L.eligible (free i)) (i : Fin g) :
    (T.receipt L free sub i).remaining L.special=free i L.special := by
  simp [SideLayout.DIndexReceipt.remaining,Trim.receipt,SideLayout.DIndexReceipt.ofSelected,
    remainder_false_at_o]

end Projection
end BHPT.PathCase.DPair
