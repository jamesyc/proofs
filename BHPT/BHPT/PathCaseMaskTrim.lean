module
public import BHPT.PathCaseActive
public import BHPT.SmallCoreHall

@[expose] public section

/-! Actual exact row trims with a simultaneous column loss cap.
The capacity proof is deterministic. It replaces the random trim
when the following A/B transfer only needs absolute row and column
loss, not relative preservation of each small qualified sublist. -/

namespace BHPT.PathCase
open BHPT.SmallCore

variable {v : Nat}

def column (L : List (Fin v)) (x : Fin v) : Nat := L.countP (· == x)

def fullColumns (L : List (Fin v)) (q : Nat) : List (Fin v) :=
  (List.finRange v).filter (fun x => decide (q≤column L x))

private theorem sum_nat_perm {X Y : List Nat} (h : X.Perm Y) : X.sum = Y.sum := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [ih]
  | swap a b X => simp [Nat.add_left_comm]
  | trans h h' ih ih' => exact ih.trans ih'

private theorem min_sum (X : List α) (f : α → Nat) (q : Nat)
    (h : ∀ x∈X,q≤f x) : X.length*q≤(X.map f).sum := by
  induction X with
  | nil => simp
  | cons x X ih =>
    have hx := h x (by simp)
    have k := ih (fun a ha => h a (by simp [ha]))
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul,List.map_cons,List.sum_cons]
    omega

theorem fullColumns_bound (L : List (Fin v)) (q b : Nat)
    (money : L.length < (b+1)*q) : (fullColumns L q).length≤b := by
  let V := List.finRange v
  let S := fullColumns L q
  have nd : S.Nodup := (List.nodup_finRange _).filter _
  have perm := Hall.perm_without (List.nodup_finRange v) nd (fun x _ => List.mem_finRange x)
  have sums := sum_nat_perm (perm.map (column L))
  rw [List.map_append,List.sum_append] at sums
  have h := min_sum S (column L) q (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
  have total : (V.map (column L)).sum = L.length := by
    simpa only [V,Series,List.finRange,List.map_ofFn,Function.comp_def,id_eq,column] using
      series_count_fibres (id : Fin v → Fin v) L
  change _ = (V.map (column L)).sum at sums
  rw [total] at sums
  have k : S.length*q ≤ L.length := by omega
  apply Classical.byContradiction
  intro notSmall
  have z : b+1≤S.length := by change ¬S.length ≤ b at notSmall; omega
  exact (Nat.not_lt_of_ge (Nat.mul_le_mul_right q z)) (Nat.lt_of_le_of_lt k money)

structure TrimJob (v : Nat) where
  stock : List (Fin v)
  nd : stock.Nodup
  keep : Nat
  fits : keep≤stock.length

namespace TrimJob

def spend (J : TrimJob v) : Nat := J.stock.length-J.keep

structure Cut (J : TrimJob v) where
  deleted : List (Fin v)
  nd : deleted.Nodup
  realizable : deleted⊆J.stock
  exact : deleted.length=J.spend

def Cut.remaining {J : TrimJob v} (C : J.Cut) : List (Fin v) :=
  Hall.without J.stock C.deleted

theorem Cut.remaining_length {J : TrimJob v} (C : J.Cut) : C.remaining.length=J.keep := by
  have h := Hall.length_without J.nd C.nd C.realizable
  change C.deleted.length+C.remaining.length=J.stock.length at h
  rw [C.exact,spend] at h
  have k := J.fits
  omega

theorem Cut.exact_edges {J : TrimJob v} (C : J.Cut) :
    (C.deleted++C.remaining).Perm J.stock := Hall.perm_without J.nd C.nd C.realizable

theorem Cut.remaining_mem {J : TrimJob v} (C : J.Cut) (x : Fin v) :
    x∈C.remaining ↔ x∈J.stock ∧ x∉C.deleted := Hall.mem_without

end TrimJob

inductive TrimBatch : List (TrimJob v) → List (Fin v) → Type
  | nil : TrimBatch [] []
  | cons {J : TrimJob v} {L : List (TrimJob v)} {removed : List (Fin v)} :
      (x : J.Cut) → TrimBatch L removed → TrimBatch (J::L) (removed++x.deleted)

namespace TrimBatch

def row : {W : List (TrimJob v)} → {D : List (Fin v)} →
    TrimBatch W D → (i : Fin W.length) → (W.get i).Cut
  | [],[],.nil,i => Fin.elim0 i
  | _::_,_,.cons a R,i => Fin.cases a (fun t => row R t) i

theorem column_legal {W : List (TrimJob v)} {D : List (Fin v)} (R : TrimBatch W D)
    (i : Fin W.length) : (R.row i).deleted⊆D := by
  induction R with
  | nil => exact Fin.elim0 i
  | cons a R ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact fun _ h => List.mem_append_right _ h
    · exact fun _ h => List.mem_append_left _ (ih j h)

theorem exact_column_ledger {W : List (TrimJob v)} {D : List (Fin v)} (R : TrimBatch W D) :
    ((List.ofFn fun i => (R.row i).deleted).flatten).Perm D := by
  induction R with
  | nil => exact .refl _
  | cons a R ih =>
    rw [List.ofFn_succ,List.flatten_cons]
    exact List.perm_append_comm.trans (ih.append_right _)

private theorem count_one (L : List (Fin v)) (d : L.Nodup) (x : Fin v) :
    column L x ≤ 1 := by
  rw [column,List.countP_eq_length_filter]
  have h : (L.filter fun a => a==x).Nodup := d.filter _
  exact Nat.le_trans (h.length_le_of_subset (l₂ := [x]) (fun y m =>
    List.mem_singleton.mpr (beq_iff_eq.mp (List.mem_filter.mp m).2))) (by simp)

/-- At every stage, the blocked full columns are bounded by globally
spent capacity, and the actual current row retains enough candidates
outside them. The proof returns one cut for every original row ID. -/
theorem choose (W : List (TrimJob v)) (used : List (Fin v)) (q b : Nat)
    (money : used.length+(W.map TrimJob.spend).sum < (b+1)*q)
    (cap : ∀ x, column used x ≤ q)
    (slack : ∀ J∈W,J.spend+b≤J.stock.length) :
    ∃ D : List (Fin v), Nonempty (TrimBatch W D) ∧ ∀ x, column (D++used) x ≤ q := by
  induction W generalizing used with
  | nil => exact ⟨[],⟨.nil⟩,cap⟩
  | cons J W ih =>
    let S := fullColumns used q
    let V := Hall.without J.stock S
    let gone := Hall.without J.stock V
    have h : S.length ≤ b := fullColumns_bound used q b (by
      simp only [List.map_cons,List.sum_cons] at money
      omega)
    have gn : gone.Nodup := Hall.without_nodup J.nd
    have gs : gone ⊆ S := by
      intro x hx
      have p := Hall.mem_without.mp hx
      apply Classical.byContradiction
      intro n
      exact p.2 (Hall.mem_without.mpr ⟨p.1,n⟩)
    have gl := gn.length_le_of_subset gs
    have vle : V⊆J.stock := fun _ hx => (Hall.mem_without.mp hx).1
    have vl := Hall.length_without J.nd (Hall.without_nodup J.nd) vle
    have s := slack J (by simp)
    have can : J.spend≤V.length := by
      change V.length+gone.length=J.stock.length at vl
      omega
    let A := V.take J.spend
    have a : A.length=J.spend := by rw [List.length_take,Nat.min_eq_left can]
    have an : A.Nodup := (List.take_sublist ..).nodup (Hall.without_nodup J.nd)
    have av : A⊆V := List.take_subset ..
    let B : J.Cut := ⟨A,an,fun _ h => vle (av h),a⟩
    have wholeNew : (A++used).length+(W.map TrimJob.spend).sum < (b+1)*q := by
      simp only [List.map_cons,List.sum_cons] at money
      rw [List.length_append,a]
      omega
    have capNew (x : Fin v) : column (A++used) x≤q := by
      unfold column
      rw [List.countP_append]
      by_cases e : x∈A
      · have r : x∉S := (Hall.mem_without.mp (av e)).2
        have lo : column used x<q := by
          apply Classical.byContradiction
          intro hn
          have u : q≤column used x := by omega
          exact r (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true u⟩)
        have k := count_one A an x
        unfold column at lo k
        omega
      · have zero : A.countP (· ==x)=0 := by
          rw [List.countP_eq_length_filter]
          apply List.length_eq_zero_iff.mpr
          exact List.eq_nil_iff_forall_not_mem.mpr (fun z hz =>
            e ((beq_iff_eq.mp (List.mem_filter.mp hz).2) ▸ (List.mem_filter.mp hz).1))
        rw [zero,Nat.zero_add]
        exact cap x
    obtain ⟨D,⟨batch⟩,hb⟩ := ih (A++used) wholeNew capNew
      (fun K hk => slack K (List.mem_cons_of_mem _ hk))
    exact ⟨D++A,⟨.cons B batch⟩,by simpa only [List.append_assoc] using hb⟩

end TrimBatch
end BHPT.PathCase
