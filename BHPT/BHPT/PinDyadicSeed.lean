module
public import BHPT.PinDyadicPlan

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
variable {l r m : Nat}

theorem any_dyadic_seed (lines : Fin m→PinColor.Line l r) (n : Nat) (scope : Fin m→Bool)
    (color : Fin m→Nat)
    (range : ∀ x,scope x=true→color x<2^n)
    (proper : ∀ {x y},possibleClash lines x y→scope x=true→scope y=true→color x≠color y) :
    Nonempty (DyadicPlan lines n scope) := by
  induction n generalizing scope color with
  | zero =>
    let A : StableMatching lines := ⟨scope,fun {x y} eq hx hy => by
      have a := range x hx
      have b := range y hy
      simp only [Nat.pow_zero] at a b
      exact proper eq hx hy (by omega)⟩
    exact ⟨.leaf A⟩
  | succ n ih =>
    let S x := scope x && decide (color x<2^n)
    let T x := scope x && decide (2^n≤color x)
    have readS (x : Fin m) (h : S x=true) : scope x=true ∧ color x<2^n :=
      ⟨(Bool.and_eq_true_iff.mp h).1,of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩
    have readT (x : Fin m) (h : T x=true) : scope x=true ∧ 2^n≤color x :=
      ⟨(Bool.and_eq_true_iff.mp h).1,of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩
    obtain ⟨A⟩ := ih S color (fun x h => (readS x h).2)
      (fun {x y} q hx hy => proper q (readS x hx).1 (readS y hy).1)
    obtain ⟨B⟩ := ih T (fun x => color x-2^n)
      (fun x h => by
        have a := range x (readT x h).1
        rw [Nat.pow_succ,Nat.mul_two] at a
        omega)
      (fun {x y} q hx hy eq => by
        have p := readT x hx
        have q' := readT y hy
        exact proper q p.1 q'.1 (by omega))
    have both (x : Fin m) (h : S x=true) : T x=false := by
      cases e : T x
      · rfl
      · exact False.elim ((Nat.not_lt_of_ge (readT x e).2) (readS x h).2)
    have combine : mergeStock S T=scope := by
      funext x
      by_cases c : color x<2^n
      · simp [mergeStock,S,T,c,Nat.not_le_of_lt c]
      · simp [mergeStock,S,T,c,Nat.le_of_not_gt c]
    exact combine ▸ ⟨.fork A B both⟩

theorem seed_from_colored_copies {C : List (PinColor.Ink l r (2^n))}
    (H : PinColor.Good C) :
    Nonempty (DyadicPlan (fun i : Fin C.length => C[i.val].1) n (fun _ => true)) := by
  apply any_dyadic_seed _ n _ (fun i : Fin C.length => C[i.val].2.val)
  · exact fun i _ => C[i.val].2.isLt
  · intro x y xy _ _ e
    obtain ⟨ne,shared⟩ := xy
    obtain ⟨u,hx,hy⟩ := (share_iff _ _).mp shared
    have colors : C[x.val].2=C[y.val].2 := Fin.ext e
    have h := List.pairwise_iff_getElem.mp H
    by_cases lt : x.val<y.val
    · exact h _ _ x.isLt y.isLt lt u hx hy colors
    · have neq : x.val≠y.val := fun he => ne (Fin.ext he)
      exact h _ _ y.isLt x.isLt (by omega) u hy hx colors.symm

end BHPT.AtomPrep.PinMerge
