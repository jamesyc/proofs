module
public import BHPT.PathChestEnergy

@[expose] public section

/-! Four-label mask codegrees on the whole guest universe imply
the robust fibre cuts on arbitrary actual guest sublists. -/
namespace BHPT.PathCase.Rect
open SmallCore

structure Scale (u n j : Nat) where
  P : Nat
  Q : Nat
  low : Nat
  joint : Nat
  u_pos : 0 < u
  P_pos : 0 < P
  Q_pos : 0 < Q
  minimum : 3600*u*Q ≤ P*n
  variance : 100*(Q*Q)*(joint*(1000*u)+3*j) + 100*(P*P)*(1000*u)*j ≤
    200*P*Q*(1000*u)*low + P*P*(1000*u)*(1000*u)

namespace Scale
variable {u n j : Nat} (R : Scale u n j)

set_option maxHeartbeats 500000 in
theorem scaled {i k : Nat} (hi : 1000*u ≤ i) (hk : 1000*u ≤ k) :
    100*(R.Q*R.Q)*(R.joint*i+3*j) + 100*(R.P*R.P)*i*j ≤
    200*R.P*R.Q*i*R.low + R.P*R.P*i*k := by
  let s := 1000*u
  have p : 0 < s := Nat.mul_pos (by decide) R.u_pos
  have a := Nat.mul_le_mul_right i R.variance
  have b := Nat.mul_le_mul_left (100*(R.Q*R.Q)*(3*j)) hi
  have c := Nat.mul_le_mul_left (R.P*R.P*(1000*u)*i) hk
  apply Nat.le_of_mul_le_mul_right _ p
  unfold s
  grind

set_option maxHeartbeats 500000 in
theorem density {i k e m t : Nat} (hi : 1000*u ≤ i) (hk : 1000*u ≤ k)
    (a : R.low*i ≤ m) (b : t ≤ (R.joint*i+3*j)*i)
    (step : 200*(R.P*i)*R.Q*m + 19*(R.P*i)*(R.P*i)*k ≤
      100*(R.Q*R.Q)*t + 100*(R.P*i*(R.P*i))*j + 20*(R.P*i)*R.Q*e) :
    3200*u*(i*k) ≤ n*e := by
  have s := Nat.mul_le_mul_right i (R.scaled hi hk)
  have x := Nat.mul_le_mul_left (200*(R.P*i)*R.Q) a
  have y := Nat.mul_le_mul_left (100*(R.Q*R.Q)) b
  have p := R.u_pos
  have pos : 0 < 2*(R.P*i) :=
    Nat.mul_pos (by decide) (Nat.mul_pos R.P_pos (by omega))
  have bound : 9*R.P*(i*k) ≤ 10*R.Q*e := by
    apply Nat.le_of_mul_le_mul_left _ pos
    grind
  have b₁ := Nat.mul_le_mul_left n bound
  have b₂ := Nat.mul_le_mul_left (9*(i*k)) R.minimum
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0 < 10 by decide) R.Q_pos)
  grind

end Scale

variable {α β : Type} [DecidableEq β]

theorem mixing {M : α → β → Bool} {X : List α} {U Y : List β} {u n : Nat}
    (R : Scale u n U.length) (hi : 1000*u ≤ X.length) (hk : 1000*u ≤ Y.length)
    (un : U.Nodup) (yn : Y.Nodup) (sub : Y ⊆ U)
    (first : ∀ x ∈ X, R.low ≤ U.countP (M x))
    (second : ∀ x ∈ X, mass X (overlap M U x) ≤ R.joint*X.length+3*U.length) :
    3200*u*(X.length*Y.length) ≤ n*(links M X Y).length := by
  rw [columns]
  exact R.density hi hk (load_lower M X U _ first) (energy_upper M X U _ second)
    (square_sum un yn sub (loads M X) _ _)

omit [DecidableEq β] in
theorem few_exceptions {M : α → β → Bool} {X : List α} {U : List β}
    {x : α} {c : Nat} (bad : α → Bool) (small : X.countP bad ≤ 3)
    (bound : ∀ y ∈ X, bad y = false → overlap M U x y ≤ c) :
    mass X (overlap M U x) ≤ c*X.length+3*U.length := by
  have h : mass X (overlap M U x) ≤ mass X (fun y => c+U.length*(if bad y then 1 else 0)) := by
    apply DegreeLedger.sum_map_le
    intro y hy
    cases e : bad y
    · simp [bound y hy e]
    · have le : overlap M U x y ≤ U.length := by
        rw [overlap,List.countP_eq_length_filter]
        exact List.length_filter_le _ _
      simp
      omega
  rw [mass_add,mass_const,mass_scale,←as_mass] at h
  rw [Nat.mul_comm 3]
  exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_left _ small) _)

end BHPT.PathCase.Rect
