module
public import BHPT.AtomDecompAEindex

@[expose] public section

/-! Explicit menu size even before excluding the forbidden words.
No factor of v is paid for each uncommitted anchor assignment. -/
namespace BHPT.AtomPrep.PinMerge.PinSurvey
open Coins Nibble Binary PinColor BulkPattern
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {P : BulkPaint v g c} {R : D.Expansion} (S : PinSurvey R P)
    {H : List (HubPlacement v g)} (A : BulkHubOffer P H)

theorem size :
    (S.columns A).length≤H.length*(D.jobs.length*(v*(2*(v+1)^K))) := by
  unfold columns
  apply Nat.le_trans (flatMap_length_bound _ _ (D.jobs.length*(v*(2*(v+1)^K))) ?_)
  · rw [List.length_attach]; exact Nat.le_refl _
  intro h _
  apply Nat.le_trans (flatMap_length_bound _ _ (v*(2*(v+1)^K)) ?_)
  · rw [List.length_finRange]; exact Nat.le_refl _
  intro a _
  apply Nat.le_trans (flatMap_length_bound _ _ (2*(v+1)^K) ?_)
  · rw [List.length_finRange]; exact Nat.le_refl _
  intro y _
  apply flatMap_length_bound _ _ ((v+1)^K)
  intro first _
  refine Nat.le_trans (flatMap_length_bound _ _ 1 ?_) ?_
  · intro X _
    unfold offer
    split <;> simp
  rw [Nat.mul_one]
  exact Nat.le_trans (bulk_patterns_count _ _)
    (Nat.pow_le_pow_right (by omega : 0<v+1) (R.free_le (BulkSeed.filler y) (fun _ _ => false) (fun _ => false) a))

theorem poly_size {k j : Nat} (n : 2≤v) (hubs : H.length≤v^k) (jobs : D.jobs.length≤v^j) :
    (S.columns A).length≤v^(k+(j+(1+(1+2*K)))) := by
  have u : v+1≤v^2 := by
    have q : v*2≤v*v := Nat.mul_le_mul_left _ n
    rw [Nat.pow_succ,Nat.pow_one]
    omega
  apply Nat.le_trans (S.size A)
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_add,Nat.pow_add,Nat.pow_one,Nat.pow_mul]
  exact Nat.mul_le_mul hubs (Nat.mul_le_mul jobs (Nat.mul_le_mul_left _
    (Nat.mul_le_mul n (Nat.pow_le_pow_left u _))))

end BHPT.AtomPrep.PinMerge.PinSurvey
