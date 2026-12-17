module
public import BHPT.PinDyadicReads
public import BHPT.PinProtectedMean

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor
variable {l r m : Nat}

structure ProtectedPlan (n : Nat) (E : List (Line l r)) (w : Line l r→Rat) where
  colored : List (Ink l r (2^n))
  exact_copies : colored.map Prod.fst=repeated (2^n) E w
  proper : Good colored
  plan : DyadicPlan (fun i : Fin colored.length => colored[i.val].1) n (fun _ => true)

theorem protected_full_plan (n : Nat) (E : List (Line l r)) (w : Line l r→Rat)
    (positive : ∀ e∈E,0≤w e)
    (cap : ∀ p,(E.map (fun e => if touch p e then w e else 0)).sum≤1) :
    Nonempty (ProtectedPlan n E w) := by
  obtain ⟨C,e,H⟩ := bipartite_coloring (repeated (2^n) E w) (rounded_capacity _ E w positive cap)
  obtain ⟨Plan⟩ := seed_from_colored_copies H
  exact ⟨⟨C,e,H,Plan⟩⟩

theorem one_hot_sum {α : Type} (A : List α) (nd : A.Nodup) (selected : α→Bool)
    (unique : ∀ ⦃x y⦄,x∈A→y∈A→x≠y→selected x=true→selected y=true→False) :
    (A.map (fun x => indicator (selected x))).sum=indicator (A.any selected) := by
  induction A with
  | nil => rfl
  | cons x L ih =>
    have nd' := List.nodup_cons.mp nd
    cases h : selected x
    · simp only [List.map_cons,List.sum_cons,List.any_cons,h,Bool.false_or]
      change 0+(L.map (fun x => indicator (selected x))).sum=_
      rw [Rat.zero_add,ih nd'.2 (fun {_ _} ha hb ne xa ya => unique
        (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb) ne xa ya)]
    · have zero a (ha : a∈L) : indicator (selected a)=0 := by
        have U := unique (List.mem_cons_self ..) (List.mem_cons_of_mem _ ha)
          (fun e => nd'.1 (e.symm ▸ ha)) h
        cases e : selected a
        · rfl
        · exact False.elim (U e)
      simp only [List.map_cons,List.sum_cons,List.any_cons,h,Bool.true_or]
      change 1+(L.map (fun x => indicator (selected x))).sum=1
      rw [List.map_congr_left zero,rat_sum_const,Rat.mul_zero,Rat.add_zero]

def markCopies (lines : Fin m→Line l r) (test : Line l r→Bool) : List (Fin m) :=
  (List.finRange m).filter (fun i => test (lines i))

theorem occupancy_is_copy_sum {lines : Fin m→Line l r} (A : StableMatching lines)
    (test : Line l r→Bool) (exclusive : ∀ e f,test e=true→test f=true→Share e f) :
    indicator ((markCopies lines test).any A.mask)=
      ((markCopies lines test).map (fun x => indicator (A.mask x))).sum := by
  symm
  apply one_hot_sum
  · exact (List.nodup_finRange _).filter _
  · intro x y hx hy ne sx sy
    apply A.true_disjoint ⟨ne,exclusive _ _ (List.mem_filter.mp hx).2 (List.mem_filter.mp hy).2⟩ sx sy

/-- Each viable pin entry, physical occupancy, or slot occupancy is
an exclusive sum over actual copy IDs. Hence its marginal inherits
the per-copy bound, with no false independence premise. -/
theorem dyadic_occupancy_interval {lines : Fin m→Line l r} {n : Nat}
    (P : DyadicPlan lines n (fun _ => true)) (s : Rat) (s0 : 0≤s) (s1 : s≤1) (d : Nat)
    (lo : Rat) (lo0 : 0≤lo) (low : lo≤((1:Rat)/2)*(s-2*s^(d+1)))
    (test : Line l r→Bool) (exclusive : ∀ e f,test e=true→test f=true→Share e f) :
    let count := ((markCopies lines test).length:Rat)
    let prob := expectation (planProb s) (planAddresses m n)
      (fun w => indicator ((markCopies lines test).any (executePlan P (readPlan w) d).mask))
    count*lo^n≤prob ∧ prob≤count*(((1:Rat)/2)*s)^n := by
  let L := markCopies lines test
  have g : (fun w => indicator (L.any (executePlan P (readPlan w) d).mask))=
      fun w => (L.map (fun x => underPlan P d x w)).sum :=
    funext (fun w => occupancy_is_copy_sum (executePlan P (readPlan w) d) test exclusive)
  change _≤expectation (planProb s) (planAddresses m n) _ ∧
      expectation (planProb s) (planAddresses m n) _≤_
  rw [g,expectation_sum]
  have e (x : Fin m) : expectation (planProb s) (planAddresses m n) (underPlan P d x)=pinPresence P s d x :=
    flat_plan_expectation P s d (fun A => indicator (A.mask x))
  have bound (x : Fin m) : lo^n≤pinPresence P s d x ∧ pinPresence P s d x≤(((1:Rat)/2)*s)^n := by
    have h := dyadic_pin_probability P s s0 s1 d lo lo0 low x
    simpa only [indicator,ite_true,Rat.mul_one] using h
  rw [List.map_congr_left (fun i _ => e i),←rat_sum_const L (lo^n),←rat_sum_const L ((((1:Rat)/2)*s)^n)]
  exact ⟨rat_sum_map_le L _ _ (fun i _ => (bound i).1),rat_sum_map_le L _ _ (fun i _ => (bound i).2)⟩

end BHPT.AtomPrep.PinMerge
