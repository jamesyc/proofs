module
public import BHPT.PathChestAbsorb

@[expose] public section

/-! Exact initial split for the cyclic engine. The reserved part
does not meet any protected inner pair. Its influence on *every*
root-neighbourhood test is bounded independently of the test order. -/

namespace BHPT.PathCase.Engine
variable {b j D t P Q r H k w : Nat} {E A R : ArcStock b}
  {core : List (Site b)} {ban : List (Fin b)}

structure Opening (E : ArcStock b) (core : List (Site b)) (ban : List (Fin b))
    (A R : ArcStock b) : Prop where
  placed : Planted E ban (reserveCost core.length) A
  universal : Absorbs A core
  exact : (A++R).Perm E
  simple : E.Nodup
  valid : Valid E
  balanced : Balanced E

namespace Opening
variable (q : Opening E core ban A R)

include q
theorem rest : Valid R ∧ R.Nodup ∧ Balanced R := by
  refine ⟨fun _ he => q.valid _ (q.exact.mem_iff.mp (List.mem_append.mpr (.inr he))),
    (List.nodup_append.mp (q.exact.symm.nodup q.simple)).2.1,?_⟩
  exact Balanced.remaining (Balanced.perm q.balanced q.exact.symm) q.universal.park.balanced

theorem keep {e : Dart (Site b)} (he : e ∈ E) (i : e.1.2 ∈ ban) (j : e.2.2 ∈ ban) :
    e ∈ R := by
  rcases List.mem_append.mp (q.exact.mem_iff.mpr he) with h | h
  · exact False.elim ((q.placed.fresh _ h).elim (fun n => n i) (fun n => n j))
  · exact h

theorem retain {c : Role} {L : List (Site b)} {z : Fin b}
    (new : z ∉ labels A) (test : canSee E c L z = true) : canSee R c L z = true := by
  apply List.all_eq_true.mpr
  intro y hy
  have u : linked E (c,z) y = true := List.all_eq_true.mp test y hy
  rw [linked,decide_eq_true_eq] at u ⊢
  rcases u with f | f
  · refine .inl ?_
    rcases List.mem_append.mp (q.exact.mem_iff.mpr f) with h|h
    · exact False.elim (new (has_labels h).1)
    · exact h
  · refine .inr ?_
    rcases List.mem_append.mp (q.exact.mem_iff.mpr f) with h|h
    · exact False.elim (new (has_labels h).2)
    · exact h

theorem stable (c : Role) (L : List (Site b)) (M : List (Fin b)) (nd : M.Nodup) :
    M.countP (canSee E c L) ≤ M.countP (canSee R c L) + 2*reserveCost core.length := by
  have n : (labels A).length ≤ 2*reserveCost core.length := by
    rw [label_count,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ q.placed.cost
  apply Nat.le_trans _ (Nat.add_le_add_left n _)
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter,← List.length_append]
  apply List.Nodup.length_le_of_subset (nd.filter _)
  intro z hz
  by_cases h : z ∈ labels A
  · exact List.mem_append.mpr (.inr h)
  · have u := List.mem_filter.mp hz
    exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨u.1,q.retain h u.2⟩))

/-- Once any number of disjoint legal triangles has been removed
from R, there is nothing left to prove about the core degrees:
the residual balance is forced. -/
theorem close {K S : ArcStock b} (cover : (K++S).Perm R)
    (p : Tiled K) (ins : onCore core S) : Tiled E := by
  have w : (K++(A++S)).Perm E := (List.perm_append_comm_assoc K A S).trans
    ((cover.append_left A).trans q.exact)
  have z := (List.nodup_append.mp (w.symm.nodup q.simple)).2.1
  have v : Valid (A++S) := fun _ m => q.valid _ (w.mem_iff.mp (List.mem_append.mpr (.inr m)))
  have d := Balanced.remaining (Balanced.perm q.balanced w.symm) p.balanced
  exact (p.add (q.universal.finish (.refl _) v z d ins)).perm w

end Opening

theorem reserve (ok : Valid E) (nd : E.Nodup) (bl : Balanced E) (rich : Reach E D)
    (core : List (Site b)) (simple : core.Nodup) (ban : List (Fin b))
    (protect : ∀ z ∈ core, z.2 ∈ ban)
    (room : ban.length + 1 + 2*reserveCost core.length ≤ D) :
    ∃ A R, Opening E core ban A R := by
  obtain ⟨A,p,q⟩ := universal_reserve ok rich core simple ban protect room
  exact ⟨A,Binary.complement E A,p,q,Binary.complement_partition nd p.once p.actual,nd,ok,bl⟩

theorem start_engine {C : Chest b j} (M : MaskCounts C t P Q r H) (rSmall : r ≤ b)
    (pairs : SidePairs C H r) (k0 : 0 < k) (base : RawReach C k)
    (wk : 512*k ≤ w) (prec : cyclicPrecision t w ≤ H) (big : cyclicCutoff t w ≤ b) :
    ∃ A, C.Frame A ∧ (∀ (L : List (Literal b j)) (h : Literal.Lawful L),
      L.length ≤ 8 → (Literal.test C L h).released C A (b/w)) ∧
      ∀ core : List (Site b), core.Nodup → ∀ ban : List (Fin b),
        (∀ v ∈ core, v.2 ∈ ban) →
        ban.length + 1 + 2*reserveCost core.length ≤ b/(512*k) →
        ∃ B R, Opening (full C A) core ban B R := by
  obtain ⟨A,f,release⟩ := cyclic_frame M rSmall pairs
    (Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) k0) wk) prec big
  exact ⟨A,f,release,reserve (valid_full f) (simple_full f) (balanced_full f)
    (directed_reach f k0 wk base release)⟩

end BHPT.PathCase.Engine
