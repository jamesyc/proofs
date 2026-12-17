module
public import BHPT.PathCaseMultiplicityNumeric
public import BHPT.PathCaseMultiplicityHistoryFloor

@[expose] public section

/-! An unconditional overload tail is combined with the success mass
of the *same* adaptive experiment. No claim about conditional
independence of the final packed paths is needed. -/
namespace BHPT.PathCase
open Coins Nibble
variable {S A R : Type} [DecidableEq A]

theorem choose_good_nonoverloaded (T : List (BoundedStep S)) (s : S)
    (W : List A) (nd : W.Nodup) (I : List R)
    (N : Nat) (N0 : 0<N) (w : W.length≤N^2) (i : I.length≤N^2)
    (M : Rat) (M0 : 0≤M) (big : 16*M^12≤(N:Rat))
    (hit : R→List S→A→Bool)
    (good : (1/16:Rat)<survivingMass T s)
    (joint : ∀ u∈I,∀ X,X.Nodup→X⊆W→X.length=12→
      manyHistory (T.map BoundedStep.trial) s (fun z=>X.all (hit u z))≤(M/(N:Rat)^2)^12) :
    ∃ z∈histories (T.map BoundedStep.trial) s,passes (T.map BoundedStep.guard) z.1=true ∧
      ∀ u∈I,W.countP (hit u z.1)<fourthUp N+12 := by
  let D := T.map BoundedStep.trial
  let pass := passes (T.map BoundedStep.guard)
  have nonneg (d : S→List (S×Rat)) (hd : d∈D) (z : S) (e : S×Rat) (he : e∈d z) : 0≤e.2 := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    exact x.nonnegative z e he
  have b := real_pair_multiplicity D s nonneg W nd I N N0 w i M M0 big hit joint
  apply Classical.byContradiction
  intro h
  have cover (z : List S×Rat) (hz : z∈histories D s) (ok : pass z.1=true) :
      (I.any fun u=>decide (fourthUp N+12≤W.countP (hit u z.1)))=true := by
    apply List.any_eq_true.mpr
    apply Classical.byContradiction
    intro no
    apply h
    refine ⟨z,hz,ok,?_⟩
    intro u hu
    exact Nat.lt_of_not_ge (fun z=>no ⟨u,hu,decide_eq_true z⟩)
  let bad := fun z=>I.any (fun u=>decide (fourthUp N+12≤W.countP (hit u z)))
  have x := history_mono D s nonneg pass bad cover
  change manyHistory D s pass≤_ at x
  unfold manyHistory pass D at x
  rw [charge_history] at x
  exact (Rat.not_lt.mpr (Rat.le_trans x b)) good

end BHPT.PathCase
