module
public import BHPT.SmallCoreMixedPalette

@[expose] public section

/-! Construct the concentrated-block heavy slots of VL §1.1.
Offsets are literal powers of two minus one; ordered differences
recover both indices without a finite-search or randomness axiom. -/
namespace BHPT.SmallCore.Heavy

def offset (j : Nat) : Nat := 2^j-1

@[simp] theorem offset_zero : offset 0=0 := rfl

theorem offset_lt {i j : Nat} (h : i<j) : offset i<offset j := by
  have a : 2^i<2^j := Nat.pow_lt_pow_right (by decide) h
  have b : 0<2^i := Nat.pow_pos (by decide)
  unfold offset
  omega

theorem offset_difference {i j : Nat} (h : i<j) :
    offset j-offset i=2^i*(2^(j-i)-1) := by
  have eq : 2^j=2^i*2^(j-i) := by
    rw [←Nat.pow_add,show i+(j-i)=j by omega]
  have a : 0<2^i := Nat.pow_pos (by decide)
  have b : 0<2^j := Nat.pow_pos (by decide)
  unfold offset
  rw [Nat.mul_sub_left_distrib,Nat.mul_one,←eq]
  omega

theorem odd_offset {j : Nat} (pos : 0<j) : offset j%2=1 := by
  cases j with
  | zero => omega
  | succ k =>
    have a : 0<2^k := Nat.pow_pos (by decide)
    unfold offset
    rw [Nat.pow_succ]
    omega

theorem two_pow_odd_unique {i j u v : Nat} (uOdd : u%2=1) (vOdd : v%2=1)
    (eq : 2^i*u=2^j*v) : i=j := by
  have noMore {a b x y : Nat} (h : a<b) (xOdd : x%2=1) (same : 2^a*x=2^b*y) : False := by
    have split : b=a+((b-a-1)+1) := by omega
    have rhs : 2^b=2^a*(2^(b-a-1)*2) := by rw [←Nat.pow_succ,←Nat.pow_add,←split]
    rw [rhs,Nat.mul_assoc] at same
    have mid := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) same
    rw [mid] at xOdd
    rw [Nat.mul_right_comm,Nat.mul_comm _ 2] at xOdd
    omega
  by_cases ij : i≤j
  · by_cases ji : j≤i
    · omega
    · exact False.elim (noMore (by omega : i<j) uOdd eq)
  · exact False.elim (noMore (by omega : j<i) vOdd eq.symm)

theorem difference_unique {i j k m : Nat} (a : i<j) (b : k<m)
    (eq : offset j-offset i=offset m-offset k) : i=k ∧ j=m := by
  rw [offset_difference a,offset_difference b] at eq
  have base : i=k := two_pow_odd_unique
    (odd_offset (by omega : 0<j-i)) (odd_offset (by omega : 0<m-k)) eq
  subst k
  have tail := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) eq
  change offset (j-i)=offset (m-i) at tail
  have eq' : j-i=m-i := by
    by_cases h : j-i≤m-i
    · by_cases r : m-i≤j-i
      · omega
      · have z := offset_lt (by omega : j-i<m-i)
        omega
    · have z := offset_lt (by omega : m-i<j-i)
      omega
  exact ⟨rfl,by omega⟩

variable {b r : Nat}

theorem offset_half (size : 2^r≤b) (j : Fin r) : 2*offset j.val<b := by
  have a := j.isLt
  have h : 2^(j.val+1)≤2^r := Nat.pow_le_pow_right (by decide) (by omega)
  have p : 0<2^j.val := Nat.pow_pos (by decide)
  rw [Nat.pow_succ,Nat.mul_comm] at h
  unfold offset
  omega

def translated (size : 2^r≤b) (x : Fin b) (j : Fin r) : Fin b :=
  ⟨if x.val+offset j.val<b then x.val+offset j.val else x.val+offset j.val-b,by
    have a := x.isLt
    have h := offset_half size j
    split <;> omega⟩

theorem translation_cases (size : 2^r≤b) (x : Fin b) (j : Fin r) :
    (translated size x j).val=x.val+offset j.val ∨
    (translated size x j).val+b=x.val+offset j.val := by
  have a := x.isLt
  have h := offset_half size j
  unfold translated
  split
  · exact .inl rfl
  · right
    change x.val+offset j.val-b+b=x.val+offset j.val
    omega

theorem translate_owner_inj (size : 2^r≤b) (j : Fin r) {x y : Fin b}
    (eq : translated size x j=translated size y j) : x=y := by
  have a := x.isLt
  have c := y.isLt
  have h := congrArg Fin.val eq
  rcases translation_cases size x j with hx | hx <;>
    rcases translation_cases size y j with hy | hy <;> apply Fin.ext <;> omega

theorem translate_role_inj (size : 2^r≤b) (x : Fin b) {j k : Fin r}
    (eq : translated size x j=translated size x k) : j=k := by
  have a := offset_half size j
  have c := offset_half size k
  have h := congrArg Fin.val eq
  have g : offset j.val=offset k.val := by
    rcases translation_cases size x j with hx | hx <;>
      rcases translation_cases size x k with hy | hy <;> omega
  apply Fin.ext
  by_cases e : j.val≤k.val
  · by_cases f : k.val≤j.val
    · omega
    · have f' := offset_lt (by omega : j.val<k.val); omega
  · have e' := offset_lt (by omega : k.val<j.val); omega

theorem no_reciprocity (size : 2^r≤b) {x y : Fin b} (j k : Fin r)
    (xy : translated size x j=y) (yx : translated size y k=x) : x=y := by
  have a := offset_half size j
  have c := offset_half size k
  have h₁ := congrArg Fin.val xy
  have h₂ := congrArg Fin.val yx
  rcases translation_cases size x j with hx | hx <;>
    rcases translation_cases size y k with hy | hy <;> apply Fin.ext <;> omega

def forwardGap (x y : Fin b) : Nat :=
  if x.val≤y.val then y.val-x.val else b+y.val-x.val

theorem forwardGap_translate (size : 2^r≤b) (x : Fin b) {j k : Fin r} (order : j.val<k.val) :
    forwardGap (translated size x j) (translated size x k)=offset k.val-offset j.val := by
  have a := offset_half size j
  have c := offset_half size k
  have f := offset_lt order
  have u := (translated size x j).isLt
  have v := (translated size x k).isLt
  unfold forwardGap
  rcases translation_cases size x j with hx | hx <;>
    rcases translation_cases size x k with hy | hy <;> split <;> omega

theorem forwardGap_reverse {x y : Fin b} (ne : x≠y) :
    forwardGap x y+forwardGap y x=b := by
  have a := x.isLt
  have c := y.isLt
  have h : x.val≠y.val := fun eq => ne (Fin.ext eq)
  unfold forwardGap
  split <;> split <;> omega

/-- Literal ordered physical pairs have a unique guest and role pair,
even when either placement wraps modulo the block size. -/
theorem ordered_pair_owner (size : 2^r≤b)
    {x y : Fin b} {j k s t : Fin r} (jk : j.val<k.val) (st : s.val<t.val)
    (lo : translated size x j=translated size y s)
    (hi : translated size x k=translated size y t) :
    x=y ∧ j=s ∧ k=t := by
  have dx := forwardGap_translate size x jk
  have dy := forwardGap_translate size y st
  rw [lo,hi,dy] at dx
  have h := difference_unique st jk dx
  have js : j=s := Fin.ext h.1.symm
  have kt : k=t := Fin.ext h.2.symm
  subst s
  exact ⟨translate_owner_inj size j lo,rfl,kt⟩

theorem no_reversed_pair (size : 2^r≤b)
    {x y : Fin b} {j k s t : Fin r} (jk : j.val<k.val) (st : s.val<t.val)
    (lo : translated size x j=translated size y t)
    (hi : translated size x k=translated size y s) : False := by
  have ne : translated size x j≠translated size x k := fun eq => by
    have h := translate_role_inj size x eq
    rw [h] at jk
    omega
  have a := forwardGap_reverse ne
  have dx := forwardGap_translate size x jk
  have dy := forwardGap_translate size y st
  rw [←lo,←hi] at dy
  have h₁ := offset_half size k
  have h₂ := offset_half size t
  omega

def owner (size : 2^r≤b) (y : Fin b) (j : Fin r) : Fin b :=
  ⟨if offset j.val≤y.val then y.val-offset j.val else y.val+b-offset j.val,by
    have h := offset_half size j
    have a := y.isLt
    split <;> omega⟩

theorem owner_maps (size : 2^r≤b) (y : Fin b) (j : Fin r) :
    translated size (owner size y j) j=y := by
  have h := offset_half size j
  have a := y.isLt
  apply Fin.ext
  unfold translated owner
  dsimp only
  split <;> split <;> omega

theorem translate_zero (size : 2^r≤b) (x : Fin b) (hr : 0<r) :
    translated size x ⟨0,hr⟩=x := by
  apply Fin.ext
  have h := translation_cases size x (⟨0,hr⟩ : Fin r)
  simp only [offset_zero,Nat.add_zero] at h
  have a := x.isLt
  omega

/-- Explicit local order cost of heavy preassignment: no asymptotic
choice of a large enough block is extracted by classical choice. -/
def heavyBlockCutoff (q r : Nat) : Nat := (2*q)*2^r

theorem heavyBlock_present (q r n : Nat) (q0 : 0<q) (order : heavyBlockCutoff q r≤n) :
    2^r≤SafePairs.evenBlock q n := by
  unfold SafePairs.evenBlock
  have nonzero : 0<2*q := by omega
  have h : 2^r≤n/(2*q) := (Nat.le_div_iff_mul_le nonzero).mpr (by
    rw [Nat.mul_comm]
    exact order)
  omega

end BHPT.SmallCore.Heavy
