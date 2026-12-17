module
public import BHPT.PathCaseMultiplicityChain
public import BHPT.AtomBulkFinishNative

@[expose] public section

/-! Finite trajectories allow a union over different date assignments
on a single unchanged adaptive experiment. Changing the guard never
changes the underlying trajectory law. -/
namespace BHPT.PathCase
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble
variable {S σ : Type}

def histories : List (S→List (S×Rat))→S→List (List S×Rat)
  | [],s => [([s],1)]
  | step::T,s => (step s).flatMap fun z=>
      (histories T z.1).map fun u=>(s::u.1,z.2*u.2)

theorem histories_nonnegative (T : List (S→List (S×Rat))) (s : S)
    (nonneg : ∀ t∈T,∀ s a,a∈t s→0≤a.2)
    (x : List S×Rat) (hx : x∈histories T s) : 0≤x.2 := by
  induction T generalizing s x with
  | nil =>
    have e := List.mem_singleton.mp hx
    subst x
    exact (by decide : (0:Rat)≤1)
  | cons t T ih =>
    obtain ⟨z,hz,w⟩ := List.mem_flatMap.mp hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp w
    exact Rat.mul_nonneg (nonneg t (by simp) _ z hz)
      (ih z.1 (fun t ht=>nonneg t (by simp [ht])) u hu)

theorem histories_root (T : List (S→List (S×Rat))) (s : S)
    (x : List S×Rat) (hx : x∈histories T s) : x.1.head?=some s := by
  cases T with
  | nil =>
    have e := List.mem_singleton.mp hx
    subst x
    rfl
  | cons t T =>
    obtain ⟨z,_,w⟩ := List.mem_flatMap.mp hx
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp w
    rfl

def passes : List (S→S→Bool)→List S→Bool
  | [],_ => true
  | f::T,a::b::H => f a b && passes T (b::H)
  | _::_,_ => false

theorem passes_step (s z : S) (u : List S) (form : u.head?=some z)
    (t : S→S→Bool) (T : List (S→S→Bool)) :
    passes (t::T) (s::u)=(t s z && passes T u) := by
  cases u with
  | nil => cases form
  | cons a A =>
    have h : a=z := Option.some.inj form
    subst a
    rfl

theorem charge_history (T : List (BoundedStep S)) (s : S) :
    ((histories (T.map BoundedStep.trial) s).map fun h=>
      h.2*indicator (passes (T.map BoundedStep.guard) h.1)).sum=survivingMass T s := by
  induction T generalizing s with
  | nil => simp [histories,passes,indicator,survivingMass,Rat.add_zero]
  | cons a T ih =>
    change (((a.trial s).flatMap fun z=>(histories (T.map BoundedStep.trial) z.1).map fun u=>(s::u.1,z.2*u.2)).map
      (fun h=>h.2*indicator (passes ((a::T).map BoundedStep.guard) h.1))).sum=_
    rw [bulk_sum_flat]
    change ((a.trial s).map (fun z=>(((histories (T.map BoundedStep.trial) z.1).map
      (fun u=>(s::u.1,z.2*u.2))).map _).sum)).sum=_
    apply congrArg List.sum
    apply List.map_congr_left
    intro z _
    rw [List.map_map]
    let H := histories (T.map BoundedStep.trial) z.1
    have join (x : List S×Rat) (hx : x∈H) :
        (z.2*x.2)*indicator (passes ((a::T).map BoundedStep.guard) (s::x.1)) =
          if a.guard s z.1 then z.2*(x.2*indicator (passes (T.map BoundedStep.guard) x.1)) else 0 := by
      rw [List.map_cons,passes_step s z.1 x.1 (histories_root _ _ x hx)]
      cases a.guard s z.1 <;> simp [indicator,Rat.mul_zero,Rat.mul_assoc]
    change (H.map (fun x=>(z.2*x.2)*indicator (passes ((a::T).map BoundedStep.guard) (s::x.1)))).sum=_
    rw [List.map_congr_left (fun x hx=>join x hx)]
    cases a.guard s z.1
    · simp [rat_sum_const,Rat.mul_zero]
    · simp only [ite_true,rat_sum_map_scale]
      exact congrArg (z.2*·) (ih z.1)

def manyHistory (T : List (S→List (S×Rat))) (s : S) (test : List S→Bool) : Rat :=
  ((histories T s).map fun h=>h.2*indicator (test h.1)).sum

theorem union_history (T : List (S→List (S×Rat))) (s : S)
    (nonneg : ∀ t∈T,∀ s a,a∈t s→0≤a.2)
    (choices : List σ) (bad : σ→List S→Bool) :
    manyHistory T s (fun x=>choices.any (fun i=>bad i x))≤
      (choices.map fun i=>manyHistory T s (bad i)).sum := by
  unfold manyHistory
  rw [rat_sum_map_swap]
  apply rat_sum_map_le
  intro h hh
  rw [rat_sum_map_scale]
  apply Rat.mul_le_mul_of_nonneg_left _ (histories_nonnegative T s nonneg h hh)
  induction choices with
  | nil => exact Rat.le_refl
  | cons a A ih =>
    cases b : bad a h.1
    · simp only [List.any_cons,b,Bool.false_or,List.map_cons,List.sum_cons,indicator,Bool.false_eq_true,ite_false,Rat.zero_add]
      exact ih
    · have z := sum_nonneg A (fun a=>indicator (bad a h.1)) (fun a _=>by
        cases bad a h.1 <;> decide)
      simp only [List.any_cons,b,Bool.true_or,List.map_cons,List.sum_cons]
      change 1≤1+(A.map (fun a=>indicator (bad a h.1))).sum
      calc
        (1:Rat) = 1+0 := (Rat.add_zero _).symm
        _ ≤ _ := Rat.add_le_add_left.mpr z

theorem scheduled_union_bound (T : List (S→List (S×Rat))) (s : S)
    (nonneg : ∀ t∈T,∀ s a,a∈t s→0≤a.2)
    (choices : List σ) (schedule : σ→List (BoundedStep S))
    (same : ∀ a∈choices,(schedule a).map BoundedStep.trial=T) :
    manyHistory T s (fun x=>choices.any (fun a=>passes ((schedule a).map BoundedStep.guard) x)) ≤
      (choices.map fun a=>((schedule a).map BoundedStep.limit).prod).sum := by
  apply Rat.le_trans (union_history T s nonneg choices (fun a=>passes ((schedule a).map BoundedStep.guard)))
  apply rat_sum_map_le
  intro a ha
  unfold manyHistory
  rw [←same a ha,charge_history]
  exact surviving_mass_capped (schedule a) s

end BHPT.PathCase
