module
public import BHPT.SmallCoreLedger
public import BHPT.SmallCoreGreedyLower

@[expose] public section

/-! VL §5: quantitative certificates for the actual least-load assignment,
with the guest IDs and the processing order unchanged. -/
namespace BHPT.SmallCore

def prefixLoad (a : Fin g→Nat) (alloc : Fin g→Fin b) (i : Fin g) (x : Fin b) : Nat :=
  Series (fun k => if k.val<i.val ∧ alloc k=x then a k else 0)

theorem prefix_le_bin (a : Fin g→Nat) (alloc : Fin g→Fin b) (i : Fin g) (x : Fin b) :
    prefixLoad a alloc i x≤binLoad a alloc x := by
  apply series_le
  intro k
  by_cases e : alloc k=x <;> simp [e]
  split <;> omega

theorem distribute_prefix_least (a : Fin g→Nat) (w : Fin (m+1)→Nat) (i : Fin g) (x : Fin (m+1)) :
    let B := distributeFrom a w
    w (B i)+prefixLoad a B i (B i)≤w x+prefixLoad a B i x := by
  induction g generalizing w with
  | zero => exact Fin.elim0 i
  | succ g ih =>
    let j := leastBin w
    let W := bump w j (a 0)
    let D := distributeFrom (fun k : Fin g => a k.succ) W
    let B := distributeFrom a w
    have pre (i : Fin g) (x : Fin (m+1)) :
        w x+prefixLoad a B i.succ x=
          W x+prefixLoad (fun k : Fin g => a k.succ) D i x := by
      unfold prefixLoad
      rw [series_succ]
      have e : (fun k : Fin g => if k.succ.val<i.succ.val ∧ B k.succ=x then a k.succ else 0)=
          (fun k : Fin g => if k.val<i.val ∧ D k=x then a k.succ else 0) := by
        funext k
        simp only [Fin.val_succ,Nat.add_lt_add_iff_right]
        rfl
      rw [e]
      change w x+((if 0<i.val+1 ∧ j=x then a 0 else 0)+_)=_
      simp only [Nat.zero_lt_succ,true_and,W,bump,Nat.add_assoc]
    refine Fin.cases ?_ (fun k => ?_) i
    · change w j+prefixLoad a B 0 j≤w x+prefixLoad a B 0 x
      have z (v : Fin (m+1)) : prefixLoad a B 0 v=0 := by
        simp only [prefixLoad,Fin.val_zero,Nat.not_lt_zero,false_and,ite_false,series_const,Nat.mul_zero]
      rw [z,z,Nat.add_zero,Nat.add_zero]
      exact leastBin_spec w x
    · change w (D k)+prefixLoad a B k.succ (D k)≤w x+prefixLoad a B k.succ x
      rw [pre,pre]
      exact ih _ _ _

theorem allocate_prefix_least (a : Fin g→Nat) (i : Fin g) (x : Fin (m+1)) :
    prefixLoad a (allocate (m:=m) a) i (allocate a i)≤prefixLoad a (allocate a) i x := by
  simpa only [allocate,Nat.zero_add] using distribute_prefix_least a (fun _ => 0) i x

theorem positive_guest {a : Fin g→Nat} {alloc : Fin g→Fin b} {x : Fin b}
    (h : 0<binLoad a alloc x) : ∃ k,alloc k=x ∧ 0<a k := by
  by_cases yes : ∃ k,alloc k=x ∧ 0<a k
  · exact yes
  have eq : (fun k => if alloc k=x then a k else 0)=(fun _ : Fin g => 0) := by
    funext k
    by_cases e : alloc k=x
    · have a0 : a k=0 := Nat.eq_zero_of_not_pos (fun pos => yes ⟨k,e,pos⟩)
      simp [e,a0]
    · simp [e]
  rw [binLoad,eq,series_const,Nat.mul_zero] at h
  omega

theorem prefix_positive_guest {a : Fin g→Nat} {alloc : Fin g→Fin b} {i : Fin g} {x : Fin b}
    (h : 0<prefixLoad a alloc i x) : ∃ k,k.val<i.val ∧ alloc k=x ∧ 0<a k := by
  by_cases yes : ∃ k,k.val<i.val ∧ alloc k=x ∧ 0<a k
  · exact yes
  have eq : (fun k => if k.val<i.val ∧ alloc k=x then a k else 0)=(fun _ : Fin g => 0) := by
    funext k
    by_cases e : k.val<i.val ∧ alloc k=x
    · have a0 : a k=0 := Nat.eq_zero_of_not_pos (fun pos => yes ⟨k,e.1,e.2,pos⟩)
      simp [e,a0]
    · simp [e]
  rw [prefixLoad,eq,series_const,Nat.mul_zero] at h
  omega

theorem last_guest {a : Fin g→Nat} {alloc : Fin g→Fin b} {x : Fin b}
    (h : 0<binLoad a alloc x) :
    ∃ i,alloc i=x ∧ (∀ k,alloc k=x→k.val≤i.val) ∧
      binLoad a alloc x=prefixLoad a alloc i x+a i := by
  let L := ((List.finRange g).filter (fun i => decide (alloc i=x))).map Fin.val
  have notNil : L≠[] := by
    obtain ⟨i,hi,_⟩ := positive_guest h
    have hit : i.val∈L := List.mem_map.mpr
      ⟨i,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hi⟩,rfl⟩
    intro e
    rw [e] at hit
    exact List.not_mem_nil hit
  obtain ⟨i,ip,eq⟩ := List.mem_map.mp (List.max_mem notNil)
  have ix := of_decide_eq_true (List.mem_filter.mp ip).2
  have last (k : Fin g) (kx : alloc k=x) : k.val≤i.val := by
    rw [eq]
    exact List.le_max_of_mem (List.mem_map.mpr
      ⟨k,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true kx⟩,rfl⟩)
  refine ⟨i,ix,last,?_⟩
  have each : (fun k => if alloc k=x then a k else 0)=
      fun k => (if k.val<i.val ∧ alloc k=x then a k else 0)+(if i=k then a i else 0) := by
    funext k
    by_cases hit : alloc k=x
    · by_cases e : i=k
      · subst k
        simp [ix]
      · have lt : k.val<i.val := by
          have le := last k hit
          have neq : i.val≠k.val := fun v => e (Fin.ext v)
          omega
        simp [hit,e,lt]
    · have e : i≠k := fun eq => hit (eq ▸ ix)
      simp [hit,e]
  unfold binLoad
  rw [each,series_add,series_point]
  rfl

theorem prefix_guest_le {a : Fin g→Nat} {alloc : Fin g→Fin b} {i k : Fin g} {x : Fin b}
    (early : k.val<i.val) (here : alloc k=x) :
    a k≤prefixLoad a alloc i x := by
  rw [←series_point k (a k)]
  apply series_le
  intro z
  by_cases eq : k=z
  · subst z
    simp [early,here]
  · simp [eq]

theorem allocate_sorted_two_to_one (a : Fin g→Nat) (n : Nat)
    (sorted : ∀ k i, k.val≤i.val→a i≤a k) (bounded : ∀ i,a i≤n)
    (total : Series a=(m+1)*n) (x y : Fin (m+1)) :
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
        rw [sum_binLoad,total] at h
        omega
    have hx := all x
    omega
  · by_cases wide : n<w x
    · exact large_two x wide
    · obtain ⟨j,nj⟩ := Classical.not_forall.mp all
      have u := large_two j (Nat.lt_of_not_ge nj)
      omega

theorem allocate_sorted_band (a : Fin g→Nat) (n : Nat)
    (sorted : ∀ k i, k.val≤i.val→a i≤a k) (bounded : ∀ i,a i≤n)
    (total : Series a=(m+1)*n) (y : Fin (m+1)) :
    n≤2*binLoad a (allocate a) y ∧ binLoad a (allocate a) y≤2*n := by
  let B : Fin g→Fin (m+1) := allocate a
  have sum := series_le (binLoad a B) (fun _ => 2*binLoad a B y)
    (fun x => allocate_sorted_two_to_one a n sorted bounded total x y)
  rw [sum_binLoad,total,series_const] at sum
  refine ⟨Nat.le_of_mul_le_mul_left sum (by omega),allocate_ceiling a bounded ?_ y⟩
  rw [total]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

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

theorem allocate_bin_count (a : Fin g→Nat) (n : Nat) (bounded : ∀ i,a i≤n)
    (total : Series a=(m+1)*n) (one : ∀ u v,2*a u≤n→2*a v≤n→u=v)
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
  have upper := allocate_ceiling a bounded (show Series a<(m+1)*(n+1) by
    rw [total]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)) x
  change binLoad a B x≤2*n at upper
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

/-- The first original guest at every bin is larger than .99 n
if a final bin is heavier than 1.99 n. -/
theorem allocate_near_first (a : Fin g→Nat) (n : Nat)
    (sorted : ∀ k i,k.val≤i.val→a i≤a k) (bounded : ∀ i,a i≤n)
    (total : Series a=(m+1)*n) (x : Fin (m+1))
    (near : 199*n<100*binLoad a (allocate a) x) :
    ∀ y : Fin (m+1),∃ first : Fin g, allocate a first=y ∧
      (∀ k,allocate a k=y→first.val≤k.val) ∧ 99*n<100*a first := by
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
      rw [sum_binLoad,total,Nat.mul_add,Nat.mul_one] at ge
      omega
  change 199*n<100*w x at near
  have bigX : 0<w x := by omega
  obtain ⟨i,ix,_,last⟩ := last_guest bigX
  change w x=prefixLoad a B i x+a i at last
  have least (y : Fin (m+1)) : prefixLoad a B i x≤prefixLoad a B i y := by
    have e := allocate_prefix_least a i y
    change prefixLoad a B i (B i)≤prefixLoad a B i y at e
    rwa [ix] at e
  have prefixCap := Nat.le_trans (least z) (Nat.le_trans (prefix_le_bin a B i z) lowZ)
  have iBig : 99*n<100*a i := by omega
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
  omega

end BHPT.SmallCore
