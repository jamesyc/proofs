module
public import BHPT.NibbleAssignment
public import BHPT.NibbleLiveCount
public import BHPT.TestSupport

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

def actualProduct (S : State G) (T : List (Factor v m)) : Rat :=
  (T.map (S.valueAt)).prod

def actualTest (S : State G) (T : ProductTest v m) : Rat := (T.map (actualProduct S)).sum

theorem actual_product_box (S : State G) (T : List (Factor v m)) (C : Rat)
    (h : ∀ f∈T,f.Boxed C) : Box (actualProduct S T) (C^T.length) := by
  induction T with
  | nil =>
    change Box 1 (C^0)
    rw [Rat.pow_zero]
    exact ⟨by decide,Rat.le_refl⟩
  | cons a T ih =>
    have q := (a.value_box S C (h a (List.mem_cons_self ..))).mul
      (ih (fun f hf => h f (List.mem_cons_of_mem a hf)))
    change Box (S.valueAt a*actualProduct S T) (C^(T.length+1))
    rw [Rat.pow_succ,Rat.mul_comm (C^T.length)]
    exact q

/-- Final replacement of every still-active reference by its actual
uncovered observable. Only actual active support positions are charged. -/
theorem terminal_test_error (S : State G) (T : ProductTest v m) (U : List (Fin v))
    (B D : Nat) (C : Rat) (c1 : 1≤C)
    (rank : ∀ t∈T,t.length≤B)
    (box : ∀ t∈T,∀ f∈t,f.Boxed C)
    (cover : ∀ t∈T,∀ f∈t,f.site∈U)
    (counts : ∀ x∈U,count T (fun t => hasSite t x)≤D) :
    Box (actualTest S T-referenceTest (freezeTest S T))
      (2*C^B*(D:Rat)*(activeOn S U:Rat)) := by
  let Y := U.filter S.active
  let K := 2*C^B
  have kp : 0≤K := Rat.mul_nonneg (by decide) (Rat.pow_nonneg (by grind))
  have pay := affected_tests_count T Y D (fun x hx => counts x (List.mem_filter.mp hx).1)
  have per t (ht : t∈T) : Box (actualProduct S t-referenceProduct (t.map (Factor.freeze S)))
      (if meetsSites t Y then K else 0) := by
    by_cases e : meetsSites t Y=true
    · rw [ite_eq_left e]
      have a := (actual_product_box S t C (box t ht)).weaken (power_exp_growth c1 (rank t ht))
      have b := reference_box (t.map (Factor.freeze S)) C (fun f hf => by
        obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
        exact (g.freeze_box S C (box t ht g hg)).2.1)
      rw [List.length_map] at b
      have r := a.sub (b.weaken (power_exp_growth c1 (rank t ht)))
      have eq : C^B+C^B=K := by dsimp [K]; grind
      rwa [eq] at r
    · rw [ite_eq_right e]
      have eq : actualProduct S t=referenceProduct (t.map (Factor.freeze S)) := by
        unfold actualProduct referenceProduct
        rw [List.map_map]
        apply congrArg List.prod
        apply List.map_congr_left
        intro f hf
        have hx : ¬f.site∈Y := fun hy =>
          e (List.any_eq_true.mpr ⟨f.site,hy,List.any_eq_true.mpr ⟨f,hf,decide_eq_true rfl⟩⟩)
        have off : S.active f.site=false := by
          cases q : S.active f.site
          · rfl
          · exact False.elim (hx (List.mem_filter.mpr ⟨cover t ht f hf,q⟩))
        simp [Factor.freeze,off]
      rw [eq,Rat.sub_self]
      exact ⟨by grind,Rat.le_refl⟩
  have all := sum_box T _ _ per
  rw [rat_sum_map_sub,←sum_filter_as_ite,rat_sum_const] at all
  have p := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr pay) kp
  change _≤((activeOn S U*D:Nat):Rat)*K at p
  rw [Rat.natCast_mul] at p
  have e : (activeOn S U:Rat)*(D:Rat)*K=2*C^B*(D:Rat)*(activeOn S U:Rat) := by dsimp [K]; grind
  rw [e] at p
  simpa only [actualTest,referenceTest,freezeTest,List.map_map,Function.comp_def] using all.weaken p

abbrev Round (v m : Nat) := (Fin m→Bool) × (Fin v→Bool)

def rawRound (ω : Address v m→Bool) : Round v m :=
  (fun e => ω (.inl e),fun x => ω (.inr x))

theorem run_append (S : State G) (L R : List (Round v m)) :
    run S (L++R)=run (run S L) R := by
  induction L generalizing S with
  | nil => rfl
  | cons a L ih =>
    cases a with
    | mk hold drop => exact ih (step S hold drop)

/-- Concatenating individually certified rounds keeps the actual matching
and the economy of both active support and drifting test values. The
hypothesis is one conditional good-round statement, not independent
parallel runs. It can be populated using the finite union lemma. -/
theorem controlled_run {ι : Type} (G : Hypergraph v m) (S : State G)
    (J : Nat) (tests : List ι) (Inv : Nat→State G→Prop)
    (support score : ι→State G→Rat) (s a b : Rat)
    (s0 : 0≤s) (s1 : s≤1) (a0 : 0≤a)
    (start : Inv 0 S)
    (next : ∀ i<J,∀ T,Inv i T → ∃ R : Round v m,
      Inv (i+1) (step T R.1 R.2) ∧ ∀ j∈tests,
       support j (step T R.1 R.2) ≤ s*support j T+a ∧ Box (score j (step T R.1 R.2)-score j T) b) :
    ∃ L : List (Round v m), L.length=J ∧ Inv J (run S L) ∧ ∀ j∈tests,
      support j (run S L) ≤ s^J*support j S+(J:Rat)*a ∧
      Box (score j (run S L)-score j S) ((J:Rat)*b) := by
  induction J with
  | zero =>
    refine ⟨[],rfl,start,fun j _ => ⟨?_,?_⟩⟩
    · change support j S≤s^0*support j S+0*a
      rw [Rat.pow_zero,Rat.one_mul,Rat.zero_mul,Rat.add_zero]
      exact Rat.le_refl
    · change Box (score j S-score j S) (0*b)
      rw [Rat.sub_self,Rat.zero_mul]
      exact ⟨by grind,Rat.le_refl⟩
  | succ J ih =>
    obtain ⟨L,len,inv,prior⟩ := ih (fun i hi => next i (by omega))
    obtain ⟨R,ri,go⟩ := next J (by omega) (run S L) inv
    refine ⟨L++[R],by simp [len],?_,?_⟩
    · rw [run_append]
      cases R <;> exact ri
    · intro j hj
      rw [run_append]
      have e : run (run S L) [R]=step (run S L) R.1 R.2 := by cases R; rfl
      rw [e]
      obtain ⟨u,w⟩ := go j hj
      obtain ⟨y,z⟩ := prior j hj
      have y' := Rat.mul_le_mul_of_nonneg_left y s0
      have cap := Rat.mul_le_mul_of_nonneg_right s1
        (Rat.mul_nonneg (Rat.natCast_nonneg : 0≤(J:Rat)) a0)
      rw [Rat.pow_succ,Rat.natCast_add]
      constructor
      · grind
      · have both := w.add z
        have eq : (score j (step (run S L) R.1 R.2)-score j (run S L))+
          (score j (run S L)-score j S)=score j (step (run S L) R.1 R.2)-score j S := by grind
        rw [eq] at both
        have q : b+(J:Rat)*b=((J:Rat)+1)*b := by grind
        rwa [q] at both

end BHPT.Nibble
