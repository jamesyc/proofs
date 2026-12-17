module
public import BHPT.TerminalScaffoldGeometry
public import BHPT.TerminalMergeCalibration

@[expose] public section

namespace BHPT.AtomPrep.Decomp.Stage

open PinMerge
def terminalScaffoldCoefficient (a : Nat) := 9*a+(4*(a*a)+2)

/-- A common polylog envelope for the exact skeleton demand, the
exceptional tally and the full separation radius of the actual
dyadic tape. This uses the genuine lower-pile multiplier, not a new
unquantified scaffold bound. -/
theorem terminal_scaffold_geometry_from_merge (v w K E t d : Nat)
    (a : Nat) (a0 : 0<a)
    (hP : 2*hubQuota w K v+1≤2^(a*(mergeLogDepth v)^5))
    (ht : t≤a*(mergeLogDepth v)^5) (hd : d+1≤a*(mergeLogDepth v)^5)
    (hE : E≤admissionLimit (2*hubQuota w K v)) :
    let z := terminalScaffoldCoefficient a*(mergeLogDepth v)^10
    let D := 2*hubQuota w K v
    D+1≤2^z ∧ 32*skeletonPerGuest v w K+1≤2^z ∧
      4*(t*(d+1))+2≤z ∧ E*D*skeletonPerGuest v w K≤2^z ∧ E≤2^z := by
  let b := mergeLogDepth v
  let z₀ := a*b^5
  let z := terminalScaffoldCoefficient a*b^10
  let Q := (2:Nat)^z₀
  let P := 2*hubQuota w K v
  let S := skeletonPerGuest v w K
  have b0 : 0<b := by unfold b mergeLogDepth; omega
  have z₁ : 1≤z₀ := Nat.mul_pos a0 (Nat.pow_pos b0)
  have Q2 : 2≤Q := by
    simpa only [Q,Nat.pow_one] using Nat.pow_le_pow_right (show 0<(2:Nat) by decide) z₁
  have D : P≤Q := Nat.le_trans (Nat.le_succ P) hP
  have sp : S≤4*Q := by
    unfold S skeletonPerGuest
    exact Nat.mul_le_mul_left 4 (Nat.le_trans (by change hubQuota w K v+1≤2*hubQuota w K v+1; omega) hP)
  have cap : 32*S+1≤2^(z₀+8) := by
    have p := Nat.mul_le_mul_left 32 sp
    rw [Nat.pow_add,show (2:Nat)^8=256 by decide,Nat.mul_comm (2^z₀) 256]
    change _≤256*Q
    change 32*S≤32*(4*Q) at p
    rw [←Nat.mul_assoc,show 32*4=128 by decide] at p
    omega
  have eQ : E≤Q^5 := by
    have P4 : P*(2*P*P)≤Q^4 := by
      have t := Nat.mul_le_mul D (Nat.mul_le_mul (Nat.mul_le_mul Q2 D) D)
      rw [show Q*(Q*Q*Q)=Q^4 by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl] at t
      exact t
    have q4 : Q≤Q^4 := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0<Q by omega) (by decide : 1≤4)
    have t := Nat.mul_le_mul_right (Q^4) Q2
    rw [Nat.mul_comm Q (Q^4),←Nat.pow_succ] at t
    unfold admissionLimit at hE
    change E≤P+P*(2*P*P) at hE
    exact Nat.le_trans (by omega : E≤2*Q^4) t
  have ex : E*P*S≤2^(7*z₀+2) := by
    have t := Nat.mul_le_mul (Nat.mul_le_mul eQ D) sp
    have i : Q^5*Q*(4*Q)=4*Q^7 := by
      rw [show Q^5*Q*(4*Q)=4*(Q^5*Q*Q) by ac_rfl,←Nat.pow_succ,←Nat.pow_succ]
    rw [i] at t
    refine Nat.le_trans t (Nat.le_of_eq ?_)
    unfold Q
    rw [←Nat.pow_mul,Nat.mul_comm z₀ 7,Nat.pow_add,Nat.mul_comm ((2:Nat)^(7*z₀))]
  have zbig : 9*z₀≤z := by
    have t := Nat.mul_le_mul_left (9*a) (Nat.pow_le_pow_right b0 (show 5≤10 by decide))
    rw [Nat.mul_assoc] at t
    exact Nat.le_trans t (Nat.mul_le_mul_right _ (by unfold terminalScaffoldCoefficient; omega))
  have rbig : 4*(t*(d+1))+2≤z := by
    have p := Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.mul_le_mul ht hd)) 2
    change _≤4*(z₀*z₀)+2 at p
    refine Nat.le_trans p ?_
    have eq : z₀*z₀=(a*a)*b^10 := by unfold z₀; rw [show 10=5+5 by decide,Nat.pow_add]; ac_rfl
    rw [eq,←Nat.mul_assoc]
    have one : 1≤b^10 := Nat.pow_pos b0
    have l := Nat.mul_le_mul_left 2 one
    rw [Nat.mul_one] at l
    apply Nat.le_trans (Nat.add_le_add_left l _)
    rw [←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by unfold terminalScaffoldCoefficient; omega)
  have mono {i : Nat} (h : i≤z) : (2:Nat)^i≤2^z := Nat.pow_le_pow_right (by decide) h
  have ep : Q^5=2^(5*z₀) := by unfold Q; rw [←Nat.pow_mul,Nat.mul_comm z₀ 5]
  have dp : P+1≤2^z := Nat.le_trans (show P+1≤2^z₀ from hP) (mono (by omega))
  exact ⟨dp,Nat.le_trans cap (mono (by omega)),rbig,
    Nat.le_trans ex (mono (by omega)),Nat.le_trans (ep ▸ eQ) (mono (by omega))⟩

end BHPT.AtomPrep.Decomp.Stage
