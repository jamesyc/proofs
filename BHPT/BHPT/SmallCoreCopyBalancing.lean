module
public import BHPT.SmallCoreCopyEquitable

@[expose] public section

/-! Equitable Δ-coloring of a bipartite multigraph, and the exact
uniform color-count case used for undamaged pairs. -/
namespace BHPT.SmallCore.BipartiteCopies.Prescribed.Plain
variable {l r p k : Nat} {G : BipartiteCopies l r p} (C : Plain G k)

def energy : Nat := mass (List.finRange k) (fun j => C.copyCount j*C.copyCount j)

theorem total : mass (List.finRange k) C.copyCount=p := by
  unfold copyCount
  rw [mass_bucket _ (List.nodup_finRange _)]
  rw [List.filter_eq_self.mpr (fun _ _ => decide_eq_true (List.mem_finRange _)),List.length_finRange]

theorem balance_transfer {a b : Fin k} (unbalanced : C.copyCount b+1<C.copyCount a) :
    ∃ T : Plain G k,T.energy<C.energy := by
  have ne : a≠b := by intro eq; subst b; omega
  obtain ⟨e,pos⟩ := C.surplus_copy_component ne (by omega)
  let T := C.paintSwap ne e
  obtain ⟨ea,eb,keep⟩ := C.swap_count ne e
  have ca : C.copyCount a=T.copyCount a+1 := by
    change _+_ = T.copyCount a+_ at ea
    omega
  have cb : T.copyCount b=C.copyCount b+1 := by
    change _+_ = T.copyCount b+_ at eb
    omega
  let A := T.copyCount a
  let B := C.copyCount b
  have ab : B<A := by omega
  let oldSquare := fun j => C.copyCount j*C.copyCount j
  let newSquare := fun j => T.copyCount j*T.copyCount j
  have balance (i : Fin k) :
      newSquare i+(if i∈[a] then 2*A+1 else 0)=
        oldSquare i+(if i∈[b] then 2*B+1 else 0) := by
    by_cases ia : i=a
    · subst i
      simp only [oldSquare,newSquare,List.mem_singleton,ite_true,ite_eq_right ne,ca]
      change A*A+(2*A+1)=(A+1)*(A+1)+0
      rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega
    · by_cases ib : i=b
      · subst i
        simp only [oldSquare,newSquare,List.mem_singleton,ite_true,ite_eq_right ne.symm,cb]
        change (B+1)*(B+1)+0=B*B+(2*B+1)
        rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
        omega
      · have iz : T.copyCount i=C.copyCount i := keep i ia ib
        simp [oldSquare,newSquare,ia,ib,iz]
  have h := congrArg (mass (List.finRange k)) (funext balance)
  rw [mass_add,mass_add,RegularGreedy.indicator_mass [a] (by simp),
    RegularGreedy.indicator_mass [b] (by simp)] at h
  simp only [List.length_singleton,Nat.mul_one] at h
  change T.energy+(2*A+1)=C.energy+(2*B+1) at h
  exact ⟨T,by omega⟩

theorem equitable (start : Plain G k) :
    ∃ T : Plain G k,∀ a b,T.copyCount a≤T.copyCount b+1 := by
  let go (n : Nat) := ∀ P : Plain G k,P.energy=n→
    ∃ T : Plain G k,∀ a b,T.copyCount a≤T.copyCount b+1
  have solve n : go n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro P eq
      by_cases ok : ∀ a b,P.copyCount a≤P.copyCount b+1
      · exact ⟨P,ok⟩
      · have ex : ∃ a b,P.copyCount b+1<P.copyCount a := by
          apply Classical.byContradiction
          intro none
          exact ok (fun a b => Nat.le_of_not_gt (fun h => none ⟨a,b,h⟩))
        obtain ⟨a,b,h⟩ := ex
        obtain ⟨P',better⟩ := P.balance_transfer h
        exact ih _ (eq ▸ better) P' rfl
  exact solve _ start rfl

theorem uniform (h : ∀ a b,C.copyCount a≤C.copyCount b+1)
    (s : Nat) (total : k*s=p) : ∀ a,C.copyCount a=s := by
  intro a
  apply Classical.byContradiction
  intro hEq
  rcases Nat.lt_or_gt_of_ne hEq with under | over
  · have lt (i : Fin k) : C.copyCount i+(if i∈[a] then 1 else 0)≤s := by
      have u := h i a
      by_cases hh : i=a
      · subst i; simp; omega
      · simp only [List.mem_singleton,ite_eq_right hh,Nat.add_zero]; omega
    have z := DegreeLedger.sum_map_le (List.finRange k) _ _ (fun i _ => lt i)
    change mass (List.finRange k) (fun i => C.copyCount i+(if i∈[a] then 1 else 0))≤
      mass (List.finRange k) (fun _ => s) at z
    rw [mass_add,RegularGreedy.indicator_mass [a] (by simp),C.total,mass_const,
      List.length_finRange,Nat.mul_comm s,total] at z
    simp at z
    omega
  · have lt (i : Fin k) : s+(if i∈[a] then 1 else 0)≤C.copyCount i := by
      have u := h a i
      by_cases hh : i=a
      · subst i; simp; omega
      · simp only [List.mem_singleton,ite_eq_right hh,Nat.add_zero]; omega
    have z := DegreeLedger.sum_map_le (List.finRange k) _ _ (fun i _ => lt i)
    change mass (List.finRange k) (fun i => s+(if i∈[a] then 1 else 0))≤
      mass (List.finRange k) C.copyCount at z
    rw [mass_add,RegularGreedy.indicator_mass [a] (by simp),C.total,mass_const,
      List.length_finRange,Nat.mul_comm s,total] at z
    simp at z
    omega

end BHPT.SmallCore.BipartiteCopies.Prescribed.Plain

namespace BHPT.SmallCore.BipartiteCopies
variable {l r p k : Nat} (G : BipartiteCopies l r p)

theorem equitable_copies
    (left : ∀ x,G.leftDegree x≤k) (right : ∀ y,G.rightDegree y≤k) :
    ∃ C : Prescribed.Plain G k,∀ a b,C.copyCount a≤C.copyCount b+1 := by
  obtain ⟨col,leftOnce,rightOnce⟩ := G.proper_rank left right
  exact Prescribed.Plain.equitable ⟨col,leftOnce,rightOnce⟩

theorem undamaged_exact {b : Nat} (G : BipartiteCopies b b p) (s : Nat) (total : b*s=p)
    (left : ∀ x,G.leftDegree x≤b) (right : ∀ y,G.rightDegree y≤b) :
    ∃ C : Prescribed.Paint G (fun _ _ => True),∀ a,C.count a=s := by
  obtain ⟨C,balanced⟩ := G.equitable_copies left right
  let P : Prescribed.Paint G (fun _ _ => True) := ⟨C.color,fun _ => True.intro,C.leftOnce,C.rightOnce⟩
  exact ⟨P,C.uniform balanced s total⟩

end BHPT.SmallCore.BipartiteCopies
