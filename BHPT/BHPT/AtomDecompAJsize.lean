module
public import BHPT.AtomDecompAJmenu

@[expose] public section

/-! A crop-independent polynomial size bound. Parent words cost
(K+1)^K rather than one choice for each original site. -/
namespace BHPT.AtomPrep.PinMerge.PinLibrary
open Coins Nibble Binary PinColor BulkPattern
variable {v g c : Nat} {P : BulkPaint v g c} (S : PinLibrary P) (K : Nat)
    {H : List (HubPlacement v g)} (A : BulkHubOffer P H)

theorem size :
    (S.columns K A).length≤H.length*((K+1)*(v*(2*((v+1)^K*(S.writers.length*(K+1)^K))))) := by
  let C := S.writers.length*(K+1)^K
  unfold columns
  apply Nat.le_trans (flatMap_length_bound _ _ ((K+1)*(v*(2*((v+1)^K*C)))) ?_)
  · rw [List.length_attach]; exact Nat.le_refl _
  intro h _
  apply Nat.le_trans (flatMap_length_bound _ _ (v*(2*((v+1)^K*C))) ?_)
  · rw [List.length_range]; exact Nat.le_refl _
  intro n h₁
  have d : n≤K := Nat.le_of_lt_succ (List.mem_range.mp h₁)
  apply Nat.le_trans (flatMap_length_bound _ _ (2*((v+1)^K*C)) ?_)
  · rw [List.length_finRange]; exact Nat.le_refl _
  intro y _
  apply flatMap_length_bound _ _ ((v+1)^K*C)
  intro first _
  apply Nat.le_trans (flatMap_length_bound _ _ C ?_)
  · exact Nat.mul_le_mul_right _ (Nat.le_trans (bulk_patterns_count _ _)
      (Nat.pow_le_pow_right (by omega : 0<v+1) d))
  intro X m
  unfold offer
  split
  · rw [List.length_map,List.length_attach]
    apply Nat.le_trans (BulkWriter.table_count S.writers K S.amp X)
    rw [bulk_patterns_size m]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0<K+1) d)
  exact Nat.zero_le _

theorem poly_size {j : Nat} (n : 2≤v) (hubs : H.length≤v^j)
    (large : K+1≤v) (law : S.writers.length≤v+1) :
    (S.columns K A).length≤v^(j+(1+(1+(1+(2*K+(2+K)))))) := by
  have u : v+1≤v^2 := by
    have q : v*2≤v*v := Nat.mul_le_mul_left _ n
    rw [Nat.pow_succ,Nat.pow_one]
    omega
  have a : (v+1)^K≤v^(2*K) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left u _
  apply Nat.le_trans (S.size K A)
  simp only [Nat.pow_add,Nat.pow_one]
  exact Nat.mul_le_mul hubs (Nat.mul_le_mul large (Nat.mul_le_mul_left _
    (Nat.mul_le_mul n (Nat.mul_le_mul a
      (Nat.mul_le_mul (Nat.le_trans law u) (Nat.pow_le_pow_left large _))))))

end BHPT.AtomPrep.PinMerge.PinLibrary
