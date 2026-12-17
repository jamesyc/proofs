module
public import BHPT.SmallCoreOrdinaryLargeAnchor

@[expose] public section

/-! Finite dyadic case partition for the two ordinary anchor sizes.
The estimates deliberately use a crude polynomial comparison so that
the stated cutoff has no real logarithms. -/
namespace BHPT.SmallCore

private theorem pow4 (x : Nat) : x^4=(x*x)*(x*x) := by
  simp [Nat.pow_succ,Nat.mul_assoc]

private theorem fourth_le_two_pow (x : Nat) (large : 16≤x) : x^4≤2^x := by
  induction x with
  | zero => omega
  | succ x ih =>
    by_cases hx : 16≤x
    · have h : 8*(x+1)≤9*x := by omega
      have p := Nat.pow_le_pow_left h 4
      rw [Nat.mul_pow,Nat.mul_pow] at p
      have q := Nat.mul_le_mul_right (x^4) (show 9^4≤2*(8^4) by decide)
      have c := Nat.le_trans p q
      rw [show (2*(8^4))*(x^4)=8^4*(2*x^4) by ac_rfl] at c
      have c' : 8^4 * (x+1)^4≤8^4*(2*x^4) := c
      have d := Nat.le_of_mul_le_mul_left c' (by decide)
      rw [Nat.pow_succ]
      exact Nat.le_trans d (by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_right _ (ih hx))
    · have h : x=15 := by omega
      subst x
      decide

theorem ordinary_big_dyadic_guard (p h : Nat) (large : 10^16≤p) (big : p≤h*h) :
    4*p≤2^(h/10-h/100) := by
  let t := h/10-h/100
  have h800 : 800≤h := by
    apply Nat.le_of_not_gt
    intro z
    have le : h≤799 := by omega
    have bad := Nat.mul_le_mul le le
    omega
  have ht : h≤20*t := by dsimp [t]; omega
  have t40 : 40≤t := by omega
  have p1 := Nat.le_trans big (Nat.mul_le_mul ht ht)
  have p2 := Nat.mul_le_mul_left 4 p1
  have sq : 1600≤t*t := Nat.mul_le_mul t40 t40
  have post := Nat.mul_le_mul_right (t*t) sq
  have e : 4*((20*t)*(20*t))=1600*(t*t) := by
    calc
      _ = (4*20*20)*(t*t) := by ac_rfl
      _ = _ := rfl
  rw [e] at p2
  have d := Nat.le_trans p2 post
  rw [← pow4] at d
  exact Nat.le_trans d (fourth_le_two_pow t (by omega))

theorem ordinary_small_dyadic_guard (p h : Nat) (large : 10^16≤p)
    (h0 : 0<h) (small : h*h≤p) :
    4*p≤2^(p/(200*h)) := by
  let b := p/(200*h)
  let d := 200*h
  have d0 : 0<d := Nat.mul_pos (by decide) h0
  have bill := Nat.mod_add_div p d
  change p%d + d*b=p at bill
  have rem := Nat.mod_lt p d0
  have pbound : p<d*(b+1) := by rw [Nat.mul_succ]; omega
  have p0 : 0<p := by omega
  have boundPos : 0<d*(b+1) := by omega
  have square := Nat.lt_trans (Nat.mul_lt_mul_of_pos_left pbound p0)
    (Nat.mul_lt_mul_of_pos_right pbound boundPos)
  have factor : (d*(b+1))*(d*(b+1))=(40000*((b+1)*(b+1)))*(h*h) := by
    change ((200*h)*(b+1))*((200*h)*(b+1))=_
    calc
      _ = ((200*200)*((b+1)*(b+1)))*(h*h) := by ac_rfl
      _ = _ := rfl
  rw [factor] at square
  have a := Nat.lt_of_lt_of_le square (Nat.mul_le_mul_left _ small)
  have plim : p<40000*((b+1)*(b+1)) := Nat.lt_of_mul_lt_mul_right a
  have b800 : 800≤b := by
    by_cases h : b+1≤800
    · have q := Nat.mul_le_mul_left 40000 (Nat.mul_le_mul h h)
      omega
    · omega
  have bdouble : b+1≤2*b := by omega
  have one := Nat.lt_of_lt_of_le plim (Nat.mul_le_mul_left 40000 (Nat.mul_le_mul bdouble bdouble))
  have rewrite : 40000*((2*b)*(2*b))=160000*(b*b) := by
    calc
      _ = (40000*2*2)*(b*b) := by ac_rfl
      _ = _ := rfl
  rw [rewrite] at one
  have mul := Nat.mul_le_mul_left 4 (Nat.le_of_lt one)
  rw [← Nat.mul_assoc] at mul
  have sq : 640000≤b*b := Nat.mul_le_mul b800 b800
  have forth := Nat.le_trans mul (Nat.mul_le_mul_right (b*b) sq)
  rw [← pow4] at forth
  exact Nat.le_trans forth (fourth_le_two_pow b (by omega))

end BHPT.SmallCore
