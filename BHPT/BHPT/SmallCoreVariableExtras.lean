module
public import BHPT.SmallCoreVariableAllocation

@[expose] public section

namespace BHPT.SmallCore

private theorem mass_mul_const (L : List α) (a : α→Nat) (c : Nat) :
    mass L (fun i => c*a i)=c*mass L a := by
  induction L with
  | nil => simp [mass]
  | cons i L ih =>
    simp only [mass,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,Nat.mul_add]

private theorem mass_series (a : Fin g→Nat) : mass (List.finRange g) a=Series a := by
  simp only [mass,Series,List.finRange,List.map_ofFn,Function.comp_def]

/-- Actual prefixes in every bin are monotonically bounded by the final
load. Since each guest goes to a least-loaded bin, its own predecessor
load is at most n, even for the slightly enlarged aggregate total. -/
theorem variable_predecessor_cap (a : Fin g→Nat) (n : Nat)
    (upper : Series a<(m+1+1)*n) (nM : n≤m+1) (i : Fin g) :
    prefixLoad a (allocate (m:=m) a) i (allocate a i)≤n := by
  let B : Fin g→Fin (m+1) := allocate a
  let w := binLoad a B
  let z := leastBin w
  have lo : w z≤n := by
    by_cases e : w z≤n
    · exact e
    · have big := series_le (fun _ : Fin (m+1) => n+1) w (fun j => by
        have h := leastBin_spec w j
        change w z≤w j at h
        omega)
      rw [series_const] at big
      change _≤Series (binLoad a B) at big
      rw [sum_binLoad] at big
      have h := variable_total_ceiling a n nM upper
      omega
  exact Nat.le_trans (allocate_prefix_least a i z)
    (Nat.le_trans (prefix_le_bin a B i z) lo)

private theorem prefix_pair_mass {a : Fin g→Nat} {B : Fin g→Fin b} {i u v : Fin g} {x : Fin b}
    (ne : u≠v) (ui : u.val<i.val) (vi : v.val<i.val) (ux : B u=x) (vx : B v=x) :
    a u+a v≤prefixLoad a B i x := by
  have h := series_le
    (fun k => (if u=k then a u else 0)+(if v=k then a v else 0))
    (fun k => if k.val<i.val ∧ B k=x then a k else 0)
    (fun k => by
      by_cases hu : u=k
      · subst k
        have hn := Ne.symm ne
        simp [ui,ux,hn]
      · by_cases hv : v=k
        · subst k
          simp [vi,vx,ne]
        · simp [hu,hv])
  rw [series_add,series_point,series_point] at h
  exact h

structure FirstRoster (a : Fin g→Nat) (m : Nat) where
  first : Fin (m+1)→Fin g
  in_bin : ∀ x,allocate a (first x)=x
  first_le : ∀ x k,allocate a k=x→(first x).val≤k.val

namespace FirstRoster
variable {a : Fin g→Nat} (W : FirstRoster a m)

def firstIDs : List (Fin g) := (List.finRange (m+1)).map W.first

def extras : List (Fin g) := (List.finRange g).filter (fun i => decide (i∉W.firstIDs))

theorem first_nd : W.firstIDs.Nodup :=
  List.Pairwise.map _ (fun x y ne eq => by
    have h := congrArg (allocate (m:=m) a) eq
    rw [W.in_bin x,W.in_bin y] at h
    exact ne h) (List.nodup_finRange _)

theorem first_iff (i : Fin g) : i∈W.firstIDs ↔ W.first (allocate a i)=i := by
  constructor
  · intro hit
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hit
    rw [W.in_bin]
  · intro same
    exact List.mem_map.mpr ⟨_,List.mem_finRange _,same⟩

theorem extras_iff (i : Fin g) : i∈W.extras ↔ W.first (allocate a i)≠i := by
  simp [extras,W.first_iff]

theorem first_extra_perm : (W.firstIDs++W.extras).Perm (List.finRange g) := by
  let P (i : Fin g) := decide (i∈W.firstIDs)
  have p : ((List.finRange g).filter P).Perm W.firstIDs := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) W.first_nd).mpr
    intro i
    simp [P]
  have q := List.filter_append_perm P (List.finRange g)
  have ext : (List.finRange g).filter (fun i => !P i)=W.extras := by
    apply List.filter_congr
    intro i _
    by_cases e : i∈W.firstIDs <;> simp [P,e]
  rw [ext] at q
  exact (p.symm.append_right _).trans q

theorem mass_partition : mass W.firstIDs a+mass W.extras a=Series a := by
  have h := (W.first_extra_perm.map a).sum_nat
  rw [List.map_append,List.sum_append] at h
  exact h.trans (mass_series a)

theorem extra_count (n κ : Nat) (κ0 : 0<κ)
    (upper : Series a<(m+1+1)*n)
    (large : ∀ x,κ*n<κ*a (W.first x)+n)
    (one : ∀ i j,2*a i≤n→2*a j≤n→i=j) :
    W.extras.length≤2*(m+1)/κ+3 := by
  let U := W.extras.filter (fun i => decide (n<2*a i))
  let V := W.extras.filter (fun i => !decide (n<2*a i))
  have vlen : V.length≤1 := by
    have vnd : V.Nodup := ((List.nodup_finRange _).filter _).filter _
    have sm (i : Fin g) (im : i∈V) : 2*a i≤n := by
      simpa using (List.mem_filter.mp im).2
    cases h : V with
    | nil => simp
    | cons x L =>
      cases L with
      | nil => simp
      | cons y L =>
        have hy := one x y (sm x (h ▸ List.mem_cons_self))
          (sm y (h ▸ List.mem_cons_of_mem x List.mem_cons_self))
        have nd : (x::y::L).Nodup := h ▸ vnd
        exact False.elim ((List.nodup_cons.mp nd).1 (hy ▸ List.mem_cons_self))
  have len := (List.filter_append_perm (fun i => decide (n<2*a i)) W.extras).length_eq
  change (U++V).length=W.extras.length at len
  rw [List.length_append] at len
  have part := RegularGreedy.mass_split W.extras (fun i => decide (n<2*a i)) a
  change mass U a+mass V a=mass W.extras a at part
  have umass := DegreeLedger.sum_map_le U (fun _ => n) (fun i => 2*a i)
    (fun i im => Nat.le_of_lt (of_decide_eq_true (List.mem_filter.mp im).2))
  change mass U (fun _ => n)≤mass U (fun i => 2*a i) at umass
  rw [mass_const,mass_mul_const] at umass
  have emass : n*(W.extras.length-1)≤2*mass W.extras a := by
    have u := Nat.mul_le_mul_left n (show W.extras.length-1≤U.length by omega)
    omega
  have fm := DegreeLedger.sum_map_le (List.finRange (m+1))
    (fun _ => κ*n) (fun x => κ*a (W.first x)+n)
    (fun x _ => Nat.le_of_lt (large x))
  change mass (List.finRange (m+1)) (fun _ => κ*n)≤
    mass (List.finRange (m+1)) (fun x => κ*a (W.first x)+n) at fm
  rw [mass_const,mass_add,mass_const,List.length_finRange,mass_mul_const] at fm
  have eq : mass (List.finRange (m+1)) (fun x => a (W.first x))=mass W.firstIDs a := by
    simp only [mass,firstIDs,List.map_map,Function.comp_def]
  rw [eq] at fm
  have eu : κ*mass W.extras a<(m+1)*n+κ*n := by
    have ut := Nat.mul_lt_mul_of_pos_left upper κ0
    rw [←W.mass_partition,Nat.mul_add,Nat.add_mul _ 1 n,Nat.one_mul,Nat.mul_add] at ut
    have ring1 : κ*n*(m+1)=κ*((m+1)*n) := by ac_rfl
    rw [ring1, Nat.mul_comm n (m+1)] at fm
    omega
  have lower := Nat.mul_le_mul_left κ emass
  have upper' := Nat.mul_lt_mul_of_pos_left eu (show 0<2 by decide)
  have combine : n*(κ*(W.extras.length-1))<n*(2*(m+1)+2*κ) := by
    calc
      _ = κ*(n*(W.extras.length-1)) := by ac_rfl
      _ ≤ κ*(2*mass W.extras a) := lower
      _ = 2*(κ*mass W.extras a) := by ac_rfl
      _ < 2*((m+1)*n+κ*n) := upper'
      _ = n*(2*(m+1)+2*κ) := by
        rw [Nat.mul_add,Nat.mul_add]
        congr 1 <;> ac_rfl
  have klt := Nat.lt_of_mul_lt_mul_left combine
  have q := (Nat.le_div_iff_mul_le κ0).mpr (show (W.extras.length-1-2)*κ≤2*(m+1) by
    have h := Nat.mul_sub_left_distrib κ (W.extras.length-1) 2
    rw [Nat.mul_comm,h]
    omega)
  omega

/-- A large extra excludes every other extra at that bin, on both
sides of its original insertion time. -/
theorem large_extra_pair (n κ : Nat) (κ10 : 10≤κ)
    (upper : Series a<(m+1+1)*n) (nM : n≤m+1)
    (sorted : ∀ k i,k.val≤i.val→a i≤a k)
    (large : ∀ x,κ*n<κ*a (W.first x)+n)
    (e : Fin g) (extra : e∈W.extras) (heavy : n≤10*a e) :
    ((List.finRange g).filter (fun i => decide (allocate (m:=m) a i=allocate a e))).Perm
      [W.first (allocate a e),e] := by
  let B : Fin g→Fin (m+1) := allocate a
  let x := B e
  let first := W.first x
  have fe : first≠e := (W.extras_iff e).mp extra
  have fbin : B first=x := W.in_bin x
  have unique (u : Fin g) (ux : B u=x) : u=first ∨ u=e := by
    by_cases uf : u=first
    · exact Or.inl uf
    by_cases ue : u=e
    · exact Or.inr ue
    have leU := W.first_le x u ux
    have leE := W.first_le x e rfl
    have fU : first.val<u.val := by
      have neq : first.val≠u.val := fun h => uf (Fin.ext h.symm)
      omega
    have fE : first.val<e.val := by
      have neq : first.val≠e.val := fun h => fe (Fin.ext h)
      omega
    have cross : ∀ q : Fin g, n≤10*a q→n<a first+a q := by
      intro q big
      have aκ := Nat.le_trans big (Nat.mul_le_mul_right (a q) κ10)
      have lower := large x
      change κ*n<κ*a first+n at lower
      apply Nat.lt_of_mul_lt_mul_left (a:=κ)
      rw [Nat.mul_add]
      omega
    by_cases early : u.val<e.val
    · have hU := Nat.le_trans heavy (Nat.mul_le_mul_left 10 (sorted u e (Nat.le_of_lt early)))
      have debit := prefix_pair_mass (a:=a) (Ne.symm uf) fE early fbin ux
      have pred := variable_predecessor_cap (m:=m) a n upper nM e
      change prefixLoad a B e x≤n at pred
      have impossible := cross u hU
      omega
    · have later : e.val<u.val := by
        have neq : e.val≠u.val := fun h => ue (Fin.ext h.symm)
        omega
      have debit := prefix_pair_mass (a:=a) fe fU later fbin rfl
      have pred := variable_predecessor_cap (m:=m) a n upper nM u
      change prefixLoad a B u (B u)≤n at pred
      rw [ux] at pred
      have impossible := cross e heavy
      omega
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
    (by simpa using fe)).mpr
  intro u
  constructor
  · intro hu
    have eq := of_decide_eq_true (List.mem_filter.mp hu).2
    exact List.mem_cons.mpr ((unique u eq).imp_right List.mem_singleton.mpr)
  · intro uMem
    have hit : B u=x := by
      rcases List.mem_cons.mp uMem with eq|eq
      · rw [eq]; exact fbin
      · rw [List.mem_singleton.mp eq]
    exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hit⟩

end FirstRoster

theorem exists_near_first_roster (a : Fin g→Nat) (n κ : Nat) (κ1 : 1≤κ)
    (sorted : ∀ k i,k.val≤i.val→a i≤a k) (bounded : ∀ i,a i≤n)
    (upper : Series a<(m+1+1)*n) (nM : n≤m+1) (x : Fin (m+1))
    (near : 2*(κ*n)<κ*binLoad a (allocate a) x+n) :
    ∃ W : FirstRoster a m,∀ y,κ*n<κ*a (W.first y)+n := by
  let pick := allocate_variable_near_first a n κ κ1 sorted bounded upper nM x near
  exact ⟨⟨fun y => Classical.choose (pick y),fun y => (Classical.choose_spec (pick y)).1,
    fun y => (Classical.choose_spec (pick y)).2.1⟩,fun y => (Classical.choose_spec (pick y)).2.2⟩

end BHPT.SmallCore
