module
public import BHPT.PathChestRowRead

@[expose] public section

/-! The codegree condition uses the number of labels on the
current layer, not the ambient host size. -/
namespace BHPT.PathCase.Engine.Round
open Nibble Linear

theorem isolated_term {α : Type} (L : List α) (hL : L.Nodup)
    (P : α → Prop) [DecidablePred P] (f : α → Rat) {u : Rat} (u0 : 0 ≤ u)
    (cap : ∀ x ∈ L, f x ≤ u) (unique : ∀ x y, P x → P y → x=y) :
    total L (fun x => if P x then f x else 0) ≤ u := by
  by_cases e : ∃ x ∈ L, P x
  · obtain ⟨x,h,p⟩ := e
    have perm : (L.filter (fun z => decide (P z))).Perm [x] := by
      apply (List.perm_ext_iff_of_nodup (hL.filter _) (by simp)).mpr
      intro z
      simp only [List.mem_filter,decide_eq_true_eq,List.mem_singleton]
      exact ⟨fun k => unique z x k.2 p,fun eq => by subst z; exact ⟨h,p⟩⟩
    have a := total_filter L (fun z => decide (P z)) f
    simp only [decide_eq_true_eq] at a
    rw [←a,total,rat_sum_perm perm,List.map_singleton,List.sum_singleton]
    exact cap x h
  · rw [total_zero (fun x hx => ite_eq_right (fun p => e ⟨x,hx,p⟩))]
    exact u0

namespace Book
variable {b : Nat} (B : Book b)

theorem pairs {A : Rat} (pos : 0 ≤ A) (budget : ∀ i, mass B.M * B.price i ≤ A)
    (size : 65536 ≤ B.M.length) (x y : Fin B.resources) :
    pairMass (List.finRange B.bids) (addressIncidence (initial B.net)) B.price x y ≤
    A/(B.M.length.log2:Rat)^3 := by
  have big : 16 ≤ B.M.length.log2 := (Nat.le_log2 (by omega)).mpr size
  have den : (B.M.length.log2:Rat)^3 ≤ mass B.M := by
    rw [←Rat.natCast_pow]
    exact Rat.natCast_le_natCast.mpr (log_cube _ big)
  have hp : 0 < (B.M.length.log2:Rat)^3 := Rat.pow_pos (Rat.natCast_pos.mpr (by omega))
  have c : 0 ≤ A/(B.M.length.log2:Rat)^3 :=
    Rat.mul_nonneg pos (Rat.le_of_lt (Rat.inv_pos.mpr hp))
  unfold pairMass
  refine isolated_term _ (List.nodup_finRange _) _ _ c ?_ ?_
  · intro i _
    apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hp),Rat.mul_comm]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right den (Rat.le_of_lt (B.price_pos i)))
      (budget i)
  · intro i j p q
    have a : ∀ z k, addressIncidence (initial B.net) z k = true → z ∈ B.net.support k :=
      fun _ _ e => of_decide_eq_true (Bool.and_eq_true _ _ |>.mp e).2
    exact B.identify p.1 (a _ _ p.2.1) (a _ _ q.2.1) (a _ _ p.2.2) (a _ _ q.2.2)

end Book
end BHPT.PathCase.Engine.Round
