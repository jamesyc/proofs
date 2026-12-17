module
public import BHPT.PathCaseMultiplicityOrientation
public import BHPT.PathCaseMultiplicityChart

@[expose] public section

namespace BHPT.PathCase.StageG
open AtomPrep AtomPrep.Parity Coins Nibble CPanel
variable {b m k : Nat} {F : Family m} {B : (i : Fin m)→BarePacking (F i)} {C : Plans B}
variable {S : Type}
local notation "V" => Fin (hostOrder b)

noncomputable def completeOrientedHit (A : Exterior C b) (x y : V) (X : List (Ticket C))
    (len : X.length=k) (d : List (Fin 2)) (h : d.length=k) : Bool :=
  (List.finRange (2*k)).all (fun i=>
    let t := endpointAt X len i
    decide (A.image (site C t).1 (site C t).2=endpointLabel x y d h i))

theorem unordered_from_real_directed (H : List (S×Rat)) (nn : ∀ z∈H,0≤z.2)
    (A : S→Exterior C b) (x y : V) (ne : x≠y)
    (X : List (Ticket C)) (len : X.length=k)
    (ok : S→Bool) (p : Rat)
    (fixed : ∀ d∈labelTuples 2 k,∀ h : d.length=k,
      weightedEvent H (fun z=>ok z&&completeOrientedHit (A z) x y X len d h)≤p^(2*k)) :
    weightedEvent H (fun z=>ok z&&X.all (actualPairHit (A z) x y))≤(2*p^2)^k := by
  classical
  let U := labelTuples 2 k
  let I (d : List (Fin 2)) (z : S) :=
    if h : d.length=k then ok z&&completeOrientedHit (A z) x y X len d h else false
  let all := fun z=>U.any (fun d=>I d z)
  have u := weighted_event_mono H nn (fun z=>ok z&&X.all (actualPairHit (A z) x y)) all (by
    intro z _ h
    obtain ⟨okz,h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨d,du,dl,read⟩ := actual_oriented_word (A z.1) x y ne X len h
    apply List.any_eq_true.mpr
    refine ⟨d,du,?_⟩
    simp only [I,dite_eq_left dl]
    refine Bool.and_eq_true_iff.mpr ⟨okz,List.all_eq_true.mpr ?_⟩
    intro i _
    exact decide_eq_true (read i))
  apply Rat.le_trans u
  apply Rat.le_trans (weighted_event_union H nn U I)
  have e (d) (du : d∈U) : weightedEvent H (I d)≤p^(2*k) := by
    have h := label_tuple_length du
    simpa only [I,dite_eq_left h] using fixed d du h
  have sum := rat_sum_map_le U _ (fun _=>p^(2*k)) e
  rw [rat_sum_const,label_tuple_count,Rat.natCast_pow,Rat.natCast_ofNat] at sum
  have p2 : (p^2)^k=p^(2*k) := by
    have e (n : Nat) : (p^2)^n=p^(2*n) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Rat.pow_succ,ih,Nat.mul_add,Nat.mul_one,rat_power_add]
    exact e k
  rw [←p2,←rat_power_mul] at sum
  exact sum

theorem repeated_guest_cannot_hit (A : Exterior C b) (x y : V) (ne : x≠y)
    (X : List (Ticket C)) (bad : ∃ a∈X,∃ d∈X,a≠d ∧ a.1=d.1) :
    X.all (actualPairHit A x y)=false := by
  obtain ⟨a,ha,d,hd,eq,row⟩ := bad
  apply Bool.eq_false_iff.mpr
  intro yes
  exact actual_pair_distinct_guest A x y ne a d eq
    (List.all_eq_true.mp yes a ha) (List.all_eq_true.mp yes d hd) row

end BHPT.PathCase.StageG
