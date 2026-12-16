module
public import ErdosPosa.Polynomial

@[expose] public section
namespace ErdosPosa

def bitBudget (n : Nat) : Nat := Nat.log2 n + 1

theorem bitBudget_pos (n : Nat) : 0 < bitBudget n := by simp [bitBudget]
theorem bitBudget_mono {a b : Nat} (h : a ≤ b) : bitBudget a ≤ bitBudget b :=
  Nat.add_le_add_right (log2_mono_for_density h) 1

theorem bitBudget_mul (a b : Nat) : bitBudget (a*b) ≤ bitBudget a+bitBudget b := by
  by_cases ha : a = 0
  · subst a
    simp [bitBudget]
  by_cases hb : b = 0
  · subst b
    simp [bitBudget]
  have aa := (Nat.log2_lt ha).mp (show a.log2 < bitBudget a by simp [bitBudget])
  have bb := (Nat.log2_lt hb).mp (show b.log2 < bitBudget b by simp [bitBudget])
  have hp := Nat.mul_lt_mul_of_lt_of_lt aa bb
  rw [← Nat.pow_add] at hp
  have nz : a*b ≠ 0 := Nat.mul_ne_zero ha hb
  exact (Nat.log2_lt nz).mpr hp

theorem bitBudget_pow (a p : Nat) : bitBudget (a^p) ≤ p*bitBudget a+1 := by
  induction p with
  | zero => simp [bitBudget]
  | succ p ih =>
    rw [Nat.pow_succ,Nat.succ_mul]
    have hm := bitBudget_mul (a^p) a
    omega

theorem succ_le_pow2 (j : Nat) : j+1 ≤ 2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hh : 0 < 2^j := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega

theorem bitBudget_le {n : Nat} (h : 0 < n) : bitBudget n ≤ n := by
  have hp : n < 2^n := Nat.lt_of_succ_le (succ_le_pow2 n)
  exact (Nat.log2_lt (by omega)).mpr hp

theorem logBudget_succ_bound (n : Nat) : logBudget n ≤ bitBudget n+1 := by
  by_cases hz : n = 0
  · subst n
    decide
  have h : n+1 ≤ 2*n := by omega
  have hm := bitBudget_mono h
  simpa only [bitBudget,logBudget,Nat.log2_two_mul hz] using hm

/-- Elementary absorption of any fixed power of a binary logarithm. -/
theorem logPower_absorb (p : Nat) : ∃ A : Nat, ∀ h, 0 < h →
    (logBudget h)^p ≤ A*h := by
  by_cases hp : p = 0
  · subst p
    exact ⟨1,fun h hh => by simpa using (Nat.succ_le_of_lt hh)⟩
  refine ⟨2*p^p,?_⟩
  intro h hh
  let j := Nat.log2 (h+1)
  let t := j/p
  have ht : j+1 ≤ p*(t+1) := by
    have h1 := Nat.lt_mul_div_succ j (show 0 < p by omega)
    simpa only [t] using (Nat.succ_le_of_lt h1)
  have hx : ((t+1)^p) ≤ 2^j := by
    have hm := Nat.pow_le_pow_left (succ_le_pow2 t) p
    rw [← Nat.pow_mul] at hm
    have hd : t*p ≤ j := Nat.div_mul_le_self j p
    exact Nat.le_trans hm (Nat.pow_le_pow_right (by decide) hd)
  have hh' : 2^j ≤ 2*h := by
    exact Nat.le_trans (Nat.log2_self_le (show h+1 ≠ 0 by omega)) (by omega)
  calc
    (logBudget h)^p ≤ (p*(t+1))^p := Nat.pow_le_pow_left ht _
    _ = p^p*(t+1)^p := Nat.mul_pow _ _ _
    _ ≤ p^p*(2*h) := Nat.mul_le_mul_left _ (Nat.le_trans hx hh')
    _ = (2*p^p)*h := by ac_rfl

theorem ninthGridSize_bag_lower {B p g : Nat} (hB : 0 < B) :
    (g+1)^2 ≤ NinthGridSize B p g := by
  have hp : 0 < (logBudget g)^p := Nat.pow_pos (bitBudget_pos (g+1))
  exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by decide))
    (Nat.le_trans (Nat.le_mul_of_pos_left _ hB) (Nat.le_mul_of_pos_right _ hp))

theorem ninthGridSize_log (B p g : Nat) :
    logBudget (NinthGridSize B p g) ≤ (bitBudget B+9+p+3)*logBudget g := by
  have ha := bitBudget_mul B ((g+1)^9)
  have hb := bitBudget_mul (B*(g+1)^9) ((logBudget g)^p)
  have hc := bitBudget_pow (g+1) 9
  have hd := bitBudget_pow (logBudget g) p
  have he := Nat.mul_le_mul_left p (bitBudget_le (bitBudget_pos (g+1)))
  have hf := logBudget_succ_bound (NinthGridSize B p g)
  change logBudget (NinthGridSize B p g) ≤ bitBudget (B*(g+1)^9*(logBudget g)^p)+1 at hf
  change bitBudget ((g+1)^9) ≤ 9*logBudget g+1 at hc
  change p * bitBudget (logBudget g) ≤ p * logBudget g at he
  have hh := Nat.le_mul_of_pos_right (bitBudget B+3) (bitBudget_pos (g+1))
  change bitBudget B+3 ≤ (bitBudget B+3)*logBudget g at hh
  have e : (bitBudget B+9+p+3)*logBudget g =
      (bitBudget B+3)*logBudget g + 9*logBudget g + p*logBudget g := by
    simp only [Nat.add_mul]; omega
  rw [e]
  omega

theorem grid_product_log (h k : Nat) :
    logBudget (gridSide h*(k+1)) ≤ 3*(logBudget h*logBudget k) := by
  have hm : gridSide h*(k+1)+1 ≤ (gridSide h+1)*(k+1) := by
    rw [Nat.add_mul,Nat.one_mul]; omega
  have hl := bitBudget_mul (gridSide h+1) (k+1)
  have hside : bitBudget (gridSide h+1) = logBudget h+1 := by
    have he : gridSide h+1=2*(h+1) := by unfold gridSide; omega
    rw [he]
    simp only [bitBudget,logBudget,Nat.log2_two_mul (show h+1 ≠ 0 by omega)]
  rw [hside] at hl
  have hi := Nat.le_trans (bitBudget_mono hm) hl
  have hh := Nat.le_mul_of_pos_right (logBudget h) (bitBudget_pos (k+1))
  have hk := Nat.le_mul_of_pos_left (logBudget k) (bitBudget_pos (h+1))
  change logBudget h ≤ logBudget h*logBudget k at hh
  change logBudget k ≤ logBudget h*logBudget k at hk
  have h1 : 1 ≤ logBudget h*logBudget k :=
    Nat.mul_pos (bitBudget_pos (h+1)) (bitBudget_pos (k+1))
  change logBudget (gridSide h*(k+1)) ≤ logBudget h+1+logBudget k at hi
  omega

private def DegreeBound (d : Nat) (f : Nat → Nat) : Prop :=
  ∃ C : Nat, ∀ h, f h ≤ C*(h+1)^d

private theorem DegreeBound.const (C : Nat) : DegreeBound 0 (fun _ => C) :=
  ⟨C,fun _ => by simp⟩

private theorem DegreeBound.identity : DegreeBound 1 id :=
  ⟨1,fun _ => by simp⟩

private theorem DegreeBound.weaken {d e : Nat} {f : Nat → Nat} (hf : DegreeBound d f)
    (he : d ≤ e) : DegreeBound e f := by
  obtain ⟨C,hC⟩ := hf
  exact ⟨C,fun b => Nat.le_trans (hC b) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) he))⟩

private theorem DegreeBound.mul {d e : Nat} {f g : Nat → Nat} (hf : DegreeBound d f)
    (hg : DegreeBound e g) : DegreeBound (d+e) (fun h => f h*g h) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨C*D,fun b => ?_⟩
  rw [Nat.pow_add]
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul (hC b) (hD b)

private theorem DegreeBound.add {d : Nat} {f g : Nat → Nat} (hf : DegreeBound d f)
    (hg : DegreeBound d g) : DegreeBound d (fun h => f h+g h) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨C+D,fun b => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add (hC b) (hD b)

set_option maxHeartbeats 2000000 in
theorem exchangeCoeff_degree_fourteen (A : Nat) :
    ∃ C : Nat, ∀ b m, 0 < b → m ≤ b^2 →
      exchangeCoefficient b (A*(b+1)^6) m ≤ C*b^14 := by
  have two := DegreeBound.const 2
  have id1 := DegreeBound.identity
  have hd : DegreeBound 1 exchangeD := two.mul ((DegreeBound.const 6).mul id1)
  have hL : DegreeBound 3 exchangeL := ((DegreeBound.const 16).mul id1).mul (hd.mul hd)
  have hT : DegreeBound 4 exchangeT := ((DegreeBound.const 8).mul hd).mul hL
  have hh : DegreeBound 8 exchangeHalf := (((DegreeBound.const 8).mul hd).mul hT).mul hL
  have hm : DegreeBound 2 (fun b => b^2) :=
    ⟨1,fun b => by simpa using (Nat.pow_le_pow_left (Nat.le_add_right b 1) 2)⟩
  have hA : DegreeBound 6 (fun b => A*(b+1)^6) := ⟨A,fun _ => Nat.le_refl _⟩
  have left : DegreeBound 14 (fun b =>
      (2*exchangeHalf b+1)*(15*(A*(b+1)^6)+2*b^2)) :=
    ((two.mul hh).add ((DegreeBound.const 1).weaken (by decide))).mul
      (((DegreeBound.const 15).mul hA).add ((two.mul hm).weaken (by decide)))
  have right : DegreeBound 10 (fun b => (2*(exchangeD b*exchangeD b)+2)*(2*exchangeHalf b)) :=
    ((two.mul (hd.mul hd)).add (two.weaken (by decide))).mul (two.mul hh)
  have hd14 : DegreeBound 14 (fun b => exchangeCoefficient b (A*(b+1)^6) (b^2)) :=
    left.add (right.weaken (by decide))
  obtain ⟨C,hC⟩ := hd14
  refine ⟨C*2^14+2,fun b m hb hm' => ?_⟩
  have hm'' : exchangeCoefficient b (A*(b+1)^6) m ≤
      exchangeCoefficient b (A*(b+1)^6) (b^2) := by
    unfold exchangeCoefficient
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hm') _)) _
  have hp : (b+1)^14 ≤ 2^14*b^14 := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) _
  exact Nat.le_trans hm'' (Nat.le_trans (hC b) (Nat.le_trans
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left C hp)
    (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))))


theorem gridSide_log (h : Nat) : logBudget (gridSide h) = logBudget h+1 := by
  have he : gridSide h+1=2*(h+1) := by unfold gridSide; omega
  unfold logBudget
  rw [he,Nat.log2_two_mul (by omega)]

/-- The final constants in Section 5 of the revised paper. The exponent
126 comes from the ninth-power grid bound and the fourteenth-power
exchange bound. Absorbing a fixed polylogarithm costs one more power. -/
theorem arithmetic_127 (B p Ce : Nat) (hB : 0 < B) :
    ∃ C : Nat, 0 < C ∧ ∀ h k, 0 < h →
      let b := NinthGridSize B p (gridSide h)
      let w := NinthGridSize B p (gridSide h*(k+1))
      (Ce*b^14*logBudget w)*k + (2*b*h^2)*k ≤ C*h^127*k*(k+1).log2 := by
  obtain ⟨A,hA⟩ := logPower_absorb (14*p+1)
  let N := (bitBudget B+9+p+3)*3
  let J := B^14*4^126*2^(14*p)
  let C := (Ce*N+2)*J*A*2+1
  refine ⟨C,by dsimp [C]; omega,?_⟩
  intro h k hh b w
  by_cases hk : k = 0
  · subst k
    simp
  let L := logBudget h
  let K := logBudget k
  have hLK : 0 < L*K := Nat.mul_pos (bitBudget_pos _) (bitBudget_pos _)
  have hw : logBudget w ≤ N*(L*K) := by
    have hb := ninthGridSize_log B p (gridSide h*(k+1))
    have hc := Nat.mul_le_mul_left (bitBudget B+9+p+3) (grid_product_log h k)
    rw [← Nat.mul_assoc] at hc
    exact Nat.le_trans hb hc
  have hp1 : (gridSide h+1)^126 ≤ 4^126*h^126 := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by unfold gridSide; omega) _
  have hp2 : (logBudget (gridSide h))^(14*p) ≤ 2^(14*p)*L^(14*p) := by
    rw [←Nat.mul_pow,gridSide_log]
    exact Nat.pow_le_pow_left (by have := bitBudget_pos (h+1); change 0 < L at this; omega) _
  have hbpow : b^14 ≤ J*(h^126*L^(14*p)) := by
    have he : b^14 = B^14*(gridSide h+1)^126*(logBudget (gridSide h))^(14*p) := by
      dsimp [b,NinthGridSize]
      rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul]
      rw [Nat.mul_comm p 14]
    rw [he]
    exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1) hp2) (by apply Nat.le_of_eq; dsimp [J]; ac_rfl)
  have hb : 0 < b := Nat.mul_pos (Nat.mul_pos hB (Nat.pow_pos (by omega)))
    (Nat.pow_pos (bitBudget_pos _))
  have hh2 : h^2 ≤ b := Nat.le_trans (Nat.pow_le_pow_left (by unfold gridSide; omega) 2)
    (ninthGridSize_bag_lower hB)
  have hsmall : 2*b*h^2 ≤ 2*b^14 := by
    have hle := Nat.mul_le_mul_left (2*b) hh2
    have he : (2*b)*b = 2*b^2 := by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc]
    rw [he] at hle
    exact Nat.le_trans hle (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hb (by decide)))
  have hcombined :
      Ce*b^14*logBudget w + 2*b*h^2 ≤ (Ce*N+2)*b^14*(L*K) := by
    have hleft := Nat.mul_le_mul_left (Ce*b^14) hw
    have hright := Nat.le_trans hsmall (Nat.le_mul_of_pos_right (2*b^14) hLK)
    rw [Nat.add_mul (Ce*N) 2 (b^14),Nat.add_mul]
    apply Nat.add_le_add _ hright
    exact Nat.le_trans hleft (Nat.le_of_eq (by ac_rfl))
  have hpowabs : L^(14*p)*L ≤ A*h := by
    rw [← Nat.pow_succ]
    exact hA h hh
  have hlogk : K ≤ 2*(k+1).log2 := by
    have hb := (Nat.le_log2 (show k+1 ≠ 0 by omega)).mpr
      (show 2^1 ≤ k+1 by omega)
    change (k+1).log2+1 ≤ 2*(k+1).log2
    omega
  calc
    _ = (Ce*b^14*logBudget w + 2*b*h^2)*k := (Nat.add_mul ..).symm
    _ ≤ ((Ce*N+2)*b^14*(L*K))*k := Nat.mul_le_mul_right _ hcombined
    _ ≤ ((Ce*N+2)*(J*(h^126*L^(14*p)))*(L*K))*k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbpow))
    _ = ((Ce*N+2)*J)*h^126*(L^(14*p)*L)*k*K := by ac_rfl
    _ ≤ ((Ce*N+2)*J)*h^126*(A*h)*k*(2*(k+1).log2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpowabs)) hlogk
    _ = ((Ce*N+2)*J*A*2)*(h^126*h)*k*(k+1).log2 := by ac_rfl
    _ = ((Ce*N+2)*J*A*2)*h^127*k*(k+1).log2 := by rw [← Nat.pow_succ h 126]
    _ ≤ C*h^127*k*(k+1).log2 := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.le_add_right _ 1)))

end ErdosPosa
