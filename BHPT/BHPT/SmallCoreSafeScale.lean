module
public import BHPT.SmallCoreHalfRows

@[expose] public section

/-! Effective arithmetic for the ordinary safe-palette lemma: choose
a reciprocal once, then compute the even block size from `n`. -/
namespace BHPT.SmallCore.SafePairs

theorem div_le_from_mul {a b d : Rat} (pos : 0<d) (h : a≤b*d) : a/d≤b := by
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  exact h

theorem le_div_from_mul {a b d : Rat} (pos : 0<d) (h : a*d≤b) : a≤b/d := by
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  exact h

def evenBlock (q n : Nat) : Nat := 2*(n/(2*q))

theorem evenBlock_pos (q n : Nat) (qPos : 0<q) (order : 2*q≤n) :
    0<evenBlock q n := by
  unfold evenBlock
  have a := Nat.div_pos order (by omega : 0<2*q)
  omega

theorem evenBlock_mul_le (q n : Nat) : q*evenBlock q n≤n := by
  unfold evenBlock
  rw [←Nat.mul_assoc,Nat.mul_comm q 2]
  exact Nat.mul_div_le _ _

/-- The block count is forced by actual remaining host size; no
independent lower-bound hypothesis on the count is used. -/
theorem block_geometry (q n s l : Nat)
    (largeQ : 10000000≤q) (order : 2*q≤n)
    (smallRemoved : 100*s≤n) (exactOrder : l*evenBlock q n+s=2*n+1) :
    100000≤l ∧ 199*n≤100*(l*evenBlock q n) ∧
      10000000*evenBlock q n≤n ∧ 0<evenBlock q n := by
  have b := evenBlock_pos q n (by omega) order
  have mul := evenBlock_mul_le q n
  have upper : 10000000*evenBlock q n≤n :=
    Nat.le_trans (Nat.mul_le_mul_right _ largeQ) mul
  have remaining : 199*n≤100*(l*evenBlock q n) := by omega
  have count : 100000≤l := by
    by_cases h : 100000≤l
    · exact h
    · have short : l*evenBlock q n≤100000*evenBlock q n :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  exact ⟨count,remaining,upper,b⟩

theorem eventual_block_geometry (d q n s l : Nat)
    (qLarge : 10000000≤q) (qSlack : 400*d≤q) (order : 2*q≤n)
    (smallRemoved : 100*s≤n) (exactOrder : l*evenBlock q n+s=2*n+1) :
    100000≤l ∧ 199*n≤100*(l*evenBlock q n) ∧
      10000000*evenBlock q n≤n ∧ 400*d*evenBlock q n≤n ∧
      0<evenBlock q n := by
  obtain ⟨a,b,c,d'⟩ := block_geometry q n s l qLarge order smallRemoved exactOrder
  exact ⟨a,b,c,Nat.le_trans (Nat.mul_le_mul_right _ qSlack) (evenBlock_mul_le q n),d'⟩

/-- From actual safe degree to an actual ordinary forest list budget.
All stock is in whole blocks and paid on the same host. -/
theorem whole_block_room (n l b k : Nat)
    (physical : 199*n≤100*(l*b)) (safe : 53*l≤100*k) :
    10547*n≤10000*(k*b) := by
  have use := Nat.mul_le_mul_right b safe
  rw [Nat.mul_assoc,Nat.mul_assoc] at use
  omega

/-- Universal arithmetic for the two-role rounding stock. Each of the
2002 potential role buckets can cost only one copy. -/
theorem safe_density (l degree selected : Nat)
    (manyBlocks : 100000≤l) (nearComplete : l≤degree+3)
    (selectedBound : 14*degree≤25*selected+25*2002) :
    53*l≤100*selected := by omega

end BHPT.SmallCore.SafePairs
