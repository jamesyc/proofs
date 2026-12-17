module
public import BHPT.PathCaseMultiplicityDates
public import BHPT.PathCaseMultiplicity

@[expose] public section

/-! Factorial moments of the original adaptive experiment, without
conditioning on its terminal success. -/
namespace BHPT.PathCase
open Coins Nibble
variable {S A R : Type} [DecidableEq A]

theorem weighted_repeated_tail
    (H : List (S×Rat)) (nn : ∀ h∈H,0≤h.2)
    (W : List A) (nd : W.Nodup) (k d : Nat) (q : Rat) (q0 : 0≤q)
    (hit : S→A→Bool)
    (joint : ∀ X,X.Nodup→X⊆W→X.length=k→
      (H.map fun z=>z.2*indicator (X.all (hit z.1))).sum≤q^k) :
    (d:Rat)^k*(H.map fun z=>z.2*indicator (decide (d+k≤W.countP (hit z.1)))).sum≤
      (W.length:Rat)^k*q^k := by
  let X := distinctTuples W k
  have cast_card (M : List (List A)) (u : A→Bool) :
      (M.countP (fun B=>B.all u):Rat)=(M.map fun B=>indicator (B.all u)).sum := by
    induction M with
    | nil => rfl
    | cons a M ih =>
      simp only [List.countP_cons,Rat.natCast_add,List.map_cons,List.sum_cons,ih,indicator]
      cases a.all u <;> simp [Rat.zero_add,Rat.add_comm]
  have E (z : S×Rat) : z.2*(hitsOn (hit z.1) W k:Rat)=
      (X.map fun D=>z.2*indicator (D.all (hit z.1))).sum := by
    rw [hitsOn,cast_card,rat_sum_map_scale]
  have upper : (H.map fun z=>z.2*(hitsOn (hit z.1) W k:Rat)).sum≤(W.length:Rat)^k*q^k := by
    rw [List.map_congr_left (fun z _=>E z),rat_sum_map_swap]
    have e := rat_sum_map_le X (fun D=>(H.map fun z=>z.2*indicator (D.all (hit z.1))).sum)
      (fun _=>q^k) (fun D h=>joint D (tuple_distinct nd h) (tuple_sub h) (tuple_length h))
    rw [rat_sum_const] at e
    apply Rat.le_trans e (Rat.mul_le_mul_of_nonneg_right _ (Rat.pow_nonneg q0))
    rw [←Rat.natCast_pow]
    exact Rat.natCast_le_natCast.mpr (tuple_count W k)
  rw [←rat_sum_map_scale]
  apply Rat.le_trans (rat_sum_map_le H _ _ ?_) upper
  intro z hz
  rw [←Rat.mul_assoc,Rat.mul_comm ((d:Rat)^k) z.2,Rat.mul_assoc]
  apply Rat.mul_le_mul_of_nonneg_left _ (nn z hz)
  by_cases u : d+k≤W.countP (hit z.1)
  · have e := Rat.natCast_le_natCast.mpr (hit_tuples_lower W (hit z.1) k d nd u)
    simpa only [indicator,decide_eq_true u,ite_true,Rat.mul_one,Rat.natCast_pow] using e
  · simp only [indicator,decide_eq_false u,Bool.false_eq_true,ite_false,Rat.mul_zero]
    exact Rat.natCast_nonneg

theorem simultaneous_weighted_tail
    (T : List (S→List (S×Rat))) (s : S)
    (nn : ∀ t∈T,∀ z e,e∈t z→0≤e.2)
    (W : List A) (nd : W.Nodup) (I : List R)
    (k d : Nat) (q : Rat) (q0 : 0≤q)
    (hit : R→List S→A→Bool)
    (joint : ∀ u∈I,∀ X,X.Nodup→X⊆W→X.length=k→
      manyHistory T s (fun z=>X.all (hit u z))≤q^k) :
    (d:Rat)^k*manyHistory T s (fun z=>I.any (fun u=>decide (d+k≤W.countP (hit u z))))≤
      (I.length:Rat)*((W.length:Rat)^k*q^k) := by
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (union_history T s nn I _) (Rat.pow_nonneg Rat.natCast_nonneg))
  rw [←rat_sum_map_scale]
  have z := rat_sum_map_le I
    (fun u=>(d:Rat)^k*manyHistory T s (fun z=>decide (d+k≤W.countP (hit u z))))
    (fun _=>(W.length:Rat)^k*q^k)
    (fun u hu=>weighted_repeated_tail (histories T s) (fun _ h=>histories_nonnegative T s nn _ h)
      W nd k d q q0 (hit u) (joint u hu))
  rw [rat_sum_const] at z
  exact z

end BHPT.PathCase
