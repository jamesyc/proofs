module
public import BHPT.SmallCoreSortedAllocation

@[expose] public section

/-! Aggregate-core §1.1 uses a slightly enlarged mean: all results
still refer to the canonical original-index allocator. -/
namespace BHPT.SmallCore

theorem variable_total_ceiling (a : Fin g→Nat) (n : Nat)
    (nM : n≤m+1) (upper : Series a<(m+1+1)*n) :
    Series a<(m+1)*(n+1) := by
  rw [Nat.add_mul,Nat.one_mul] at upper
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem allocate_variable_two_to_one (a : Fin g→Nat) (n : Nat)
    (sorted : ∀ k i, k.val≤i.val→a i≤a k) (bounded : ∀ i,a i≤n)
    (total : (m+1)*n≤Series a) (x y : Fin (m+1)) :
    binLoad a (allocate a) x≤2*binLoad a (allocate a) y := by
  let B : Fin g→Fin (m+1) := allocate a
  let w := binLoad a B
  have large_two (v : Fin (m+1)) (wide : n<w v) : w v≤2*w y := by
    have pos : 0<binLoad a B v := Nat.lt_of_le_of_lt (Nat.zero_le n) wide
    obtain ⟨i,ib,_,last⟩ := last_guest pos
    change w v=prefixLoad a B i v+a i at last
    have rem : 0<prefixLoad a B i v := by have q := bounded i; omega
    obtain ⟨k,ki,kv,_⟩ := prefix_positive_guest rem
    have kLo := Nat.le_trans (sorted k i (Nat.le_of_lt ki))
      (prefix_guest_le (a:=a) ki kv)
    have least := allocate_prefix_least a i y
    change prefixLoad a B i (B i)≤prefixLoad a B i y at least
    rw [ib] at least
    have cap := prefix_le_bin a B i y
    change _≤w y at cap
    omega
  change w x≤2*w y
  by_cases all : ∀ j,w j≤n
  · have exactly : n≤w y := by
      by_cases le : n≤w y
      · exact le
      · have h := series_le
          (fun j : Fin (m+1) => w j + (if y=j then 1 else 0))
          (fun _ => n) (fun j => by
            by_cases e : y=j
            · subst j
              simp only [ite_true]
              omega
            · simpa only [ite_eq_right e,Nat.add_zero] using all j)
        rw [series_add,series_point,series_const] at h
        change Series (binLoad a B)+1≤_ at h
        rw [sum_binLoad] at h
        omega
    have hx := all x
    omega
  · by_cases wide : n<w x
    · exact large_two x wide
    · obtain ⟨j,nj⟩ := Classical.not_forall.mp all
      have u := large_two j (Nat.lt_of_not_ge nj)
      omega

theorem allocate_variable_band (a : Fin g→Nat) (n : Nat)
    (sorted : ∀ k i, k.val≤i.val→a i≤a k) (bounded : ∀ i,a i≤n)
    (lower : (m+1)*n≤Series a) (upper : Series a<(m+1+1)*n) (nM : n≤m+1) (y : Fin (m+1)) :
    n≤2*binLoad a (allocate a) y ∧ binLoad a (allocate a) y≤2*n := by
  let B : Fin g→Fin (m+1) := allocate a
  have sum := series_le (binLoad a B) (fun _ => 2*binLoad a B y)
    (fun x => allocate_variable_two_to_one a n sorted bounded lower x y)
  rw [sum_binLoad,series_const] at sum
  exact ⟨Nat.le_of_mul_le_mul_left (Nat.le_trans lower sum) (by omega),
    allocate_ceiling a bounded (variable_total_ceiling a n nM upper) y⟩

private theorem short_list {L : List α} (nd : L.Nodup)
    (one : ∀ u∈L,∀ v∈L,u=v) : L.length≤1 := by
  cases L with
  | nil => simp
  | cons u L =>
    cases L with
    | nil => simp
    | cons v L =>
      exact False.elim ((List.nodup_cons.mp nd).1
        ((one u List.mem_cons_self v (List.mem_cons_of_mem u List.mem_cons_self)).symm ▸ List.mem_cons_self))

theorem allocate_variable_bin_count (a : Fin g→Nat) (n : Nat) (bounded : ∀ i,a i≤n)
    (upper : Series a<(m+1+1)*n) (nM : n≤m+1) (one : ∀ u v,2*a u≤n→2*a v≤n→u=v)
    (x : Fin (m+1)) :
    ((List.finRange g).filter (fun i => decide (allocate a i=x))).length≤4 := by
  let B : Fin g→Fin (m+1) := allocate a
  let L := (List.finRange g).filter (fun i => decide (B i=x))
  let yes (i : Fin g) := decide (n<2*a i)
  let U := L.filter yes
  let V := L.filter (fun i => !yes i)
  have vst (i : Fin g) (im : i∈V) : 2*a i≤n := by
    have h := (List.mem_filter.mp im).2
    simpa [yes] using h
  have vc : V.length≤1 := short_list (((List.nodup_finRange _).filter _).filter _)
    (fun u um v vm => one u v (vst u um) (vst v vm))
  have len := (List.filter_append_perm yes L).length_eq
  change (U++V).length=L.length at len
  rw [List.length_append] at len
  have raw := DegreeLedger.sum_filter_as_weight (List.finRange g) (fun i => decide (B i=x)) a
  have base : mass L a=binLoad a B x := by
    change (List.map a (List.filter (fun i => decide (B i=x)) (List.finRange g))).sum=_
    rw [raw]
    simp only [decide_eq_true_eq,binLoad,Series,List.finRange,List.map_ofFn,Function.comp_def]
  have split := RegularGreedy.mass_split L yes a
  change mass U a+mass V a=mass L a at split
  have height := allocate_ceiling a bounded (variable_total_ceiling a n nM upper) x
  change binLoad a B x≤2*n at height
  have cmp := DegreeLedger.sum_map_le U (fun _ => n+1) (fun i => 2*a i)
    (fun i im => by
      have q := of_decide_eq_true (List.mem_filter.mp im).2
      change n<2*a i at q
      omega)
  have dbl : mass U (fun i => 2*a i)=2*mass U a := by
    induction U with
    | nil => rfl
    | cons i U ih => simp only [mass,List.map_cons,List.sum_cons] at ih ⊢; rw [ih,Nat.mul_add]
  change mass U (fun _ => n+1)≤mass U (fun i => 2*a i) at cmp
  rw [mass_const,dbl] at cmp
  have sz : U.length≤3 := by
    by_cases h : U.length≤3
    · exact h
    · have bigger := Nat.mul_le_mul_left (n+1) (show 4≤U.length by omega)
      omega
  change L.length≤4
  omega

/-- The first original guest at every bin is larger than (1−1/κ)n
if a final bin is heavier than (2−1/κ)n. The inequalities use natural products. -/
theorem allocate_variable_near_first (a : Fin g→Nat) (n κ : Nat) (κ1 : 1≤κ)
    (sorted : ∀ k i,k.val≤i.val→a i≤a k) (bounded : ∀ i,a i≤n)
    (upper : Series a<(m+1+1)*n) (nM : n≤m+1) (x : Fin (m+1))
    (near : 2*(κ*n)<κ*binLoad a (allocate a) x+n) :
    ∀ y : Fin (m+1),∃ first : Fin g, allocate a first=y ∧
      (∀ k,allocate a k=y→first.val≤k.val) ∧ κ*n<κ*a first+n := by
  let B : Fin g→Fin (m+1) := allocate a
  let w := binLoad a B
  let z := leastBin w
  have lowZ : w z≤n := by
    by_cases fine : w z≤n
    · exact fine
    · have ge := series_le (fun _ : Fin (m+1) => n+1) w (fun j => by
        have h := leastBin_spec w j
        change w z≤w j at h
        omega)
      rw [series_const] at ge
      change _≤Series (binLoad a B) at ge
      rw [sum_binLoad] at ge
      have lt := variable_total_ceiling a n nM upper
      omega
  change 2*(κ*n)<κ*w x+n at near
  have nκ : n≤κ*n := by simpa using Nat.mul_le_mul_right n κ1
  have xwide : n<w x := by
    by_cases le : w x≤n
    · have cmp := Nat.mul_le_mul_left κ le
      omega
    · omega
  have bigX : 0<w x := Nat.lt_of_le_of_lt (Nat.zero_le n) xwide
  obtain ⟨i,ix,_,last⟩ := last_guest bigX
  change w x=prefixLoad a B i x+a i at last
  have least (y : Fin (m+1)) : prefixLoad a B i x≤prefixLoad a B i y := by
    have e := allocate_prefix_least a i y
    change prefixLoad a B i (B i)≤prefixLoad a B i y at e
    rwa [ix] at e
  have prefixCap := Nat.le_trans (least z) (Nat.le_trans (prefix_le_bin a B i z) lowZ)
  have iBig : κ*n<κ*a i+n := by
    rw [last,Nat.mul_add] at near
    have cmp := Nat.mul_le_mul_left κ prefixCap
    omega
  have prePos : 0<prefixLoad a B i x := by have q := bounded i; omega
  intro y
  obtain ⟨k,ki,ky,_⟩ := prefix_positive_guest (Nat.lt_of_lt_of_le prePos (least y))
  let L := ((List.finRange g).filter (fun i => decide (B i=y))).map Fin.val
  have nonempty : L≠[] := by
    have hit : k.val∈L := List.mem_map.mpr
      ⟨k,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true ky⟩,rfl⟩
    intro eq
    rw [eq] at hit
    exact List.not_mem_nil hit
  obtain ⟨j,jm,je⟩ := List.mem_map.mp (List.min_mem nonempty)
  have earliest (u : Fin g) (um : B u=y) : j.val≤u.val := by
    rw [je]
    exact List.min_le_of_mem (List.mem_map.mpr
      ⟨u,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true um⟩,rfl⟩)
  refine ⟨j,of_decide_eq_true (List.mem_filter.mp jm).2,earliest,?_⟩
  have measure := sorted j i (Nat.le_trans (earliest k ky) (Nat.le_of_lt ki))
  have result := Nat.mul_le_mul_left κ measure
  omega

end BHPT.SmallCore
