module
public import ErdosPosa.Reduction

@[expose] public section
namespace ErdosPosa

private theorem le_power_log (x : Nat) : x ≤ 2^(x.log2+1) := by
  by_cases hx : x = 0
  · simp [hx]
  · exact Nat.le_of_lt ((Nat.log2_lt hx).1 (by omega))

private theorem succ_le_two_pow (h : Nat) : h+1 ≤ 2^(h+1) := by
  induction h with
  | zero => decide
  | succ h ih =>
    have hp : 0 < 2^(h+1) := Nat.pow_pos (by decide)
    have hg : 2^(h+1)+1 ≤ 2^(h+1)*2 := by omega
    exact Nat.le_trans (Nat.add_le_add_right ih 1) hg

theorem log_budget_polynomial_width {B h k p w : Nat}
    (hw : w ≤ (B*(h+1)*(k+1))^p) :
    logBudget w ≤ (p*(B+h+3)+2)*logBudget k := by
  let l := logBudget k
  let s := B+h+2+l
  have hl : 1 ≤ l := by simp [l, logBudget]
  have hB : B ≤ 2^(B+1) :=
    Nat.le_trans (le_power_log B)
      (Nat.pow_le_pow_right (by decide) (by have := Nat.log2_le_self B; omega))
  have hh := succ_le_two_pow h
  have hk : k+1 ≤ 2^l := le_power_log (k+1)
  have base : B*(h+1)*(k+1) ≤ 2^s := by
    dsimp [s]
    have hh' := Nat.mul_le_mul (Nat.mul_le_mul hB hh) hk
    rw [← Nat.pow_add, ← Nat.pow_add] at hh'
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      show (1:Nat)+1 = 2 by decide] using hh'
  have hw' : w ≤ 2^(s*p) := by
    rw [Nat.pow_mul]
    exact Nat.le_trans hw (Nat.pow_le_pow_left base p)
  have hw'' : w+1 ≤ 2^(s*p+1) := by
    rw [Nat.pow_succ]
    have hp : 0 < 2^(s*p) := Nat.pow_pos (by decide)
    omega
  have lw : logBudget w ≤ s*p+2 := by
    have hv : (w+1).log2 ≤ s*p+1 := by
      by_cases hn : (w+1).log2 ≤ s*p+1
      · exact hn
      · exfalso
        have hcontra := (Nat.le_log2 (show w+1 ≠ 0 by omega)).mp (show s*p+2 ≤ (w+1).log2 by omega)
        rw [show s*p+2 = (s*p+1)+1 by omega, Nat.pow_succ] at hcontra
        have hp : 0 < 2^(s*p+1) := Nat.pow_pos (by decide)
        omega
    unfold logBudget
    omega
  have hs : s ≤ (B+h+3)*l := by
    dsimp [s]
    have hh' := Nat.le_mul_of_pos_right (B+h+2) (show 0 < l by omega)
    rw [show B+h+3 = (B+h+2)+1 by omega, Nat.add_mul, Nat.one_mul]
    omega
  have hp := Nat.mul_le_mul_left p hs
  have htwo := Nat.le_mul_of_pos_right 2 (show 0 < l by omega)
  have goalHelp : p*s+2 ≤ (p*(B+h+3)+2)*l := by
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  exact Nat.le_trans lw (by simpa only [Nat.mul_comm s p] using goalHelp)

/-- The connected case, with an explicit polynomial in h and the integer
binary-log factor. The sole original paper lemma assumed here is the
retirement construction; excluded-grid supplies the excluded-width input. -/
theorem connected_polynomial_bound {V P : Type} {H : Graph P} {G : Graph V} {R : Region V}
    (hc : Connected H) {h k B p C a w : Nat}
    (hk : ¬Nonempty (Packing H G R (k+1)))
    (hw : w ≤ (B*(h+1)*(k+1))^p)
    (excluded_width : (¬HasModel (copyGraph H (k+1)) G R) →
      Nonempty (TreeDecomposition G R w))
    (retire : ∀ S, TreeDecomposition G S w → HasModel H G S →
      Nonempty (Retirement H G S (C*(h+1)^a*logBudget w))) :
    ∃ Z : List V,
      Z.length ≤ C*(h+1)^a*(p*(B+h+3)+2)*k*logBudget k ∧ Cover H G R Z := by
  obtain ⟨Z,hZ,hcov⟩ := connected_reduction hc hk excluded_width retire
  have hl := log_budget_polynomial_width hw
  refine ⟨Z,Nat.le_trans hZ ?_,hcov⟩
  have hm := Nat.mul_le_mul_right k (Nat.mul_le_mul_left (C*(h+1)^a) hl)
  simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hm

end ErdosPosa
