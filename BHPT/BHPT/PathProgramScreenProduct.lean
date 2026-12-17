module
public import BHPT.PathProgramScreen

@[expose] public section

namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary FamilyAnchorState NativeAnchorRun SmallMenu
variable {g n c d h w K k l v D E m b r z χ : Nat} {F : Family g}
    {a ζ ε π τ : Rat}


namespace PathOpening
variable {U : Orders c d h} {P : (i : Fin g)→BarePacking (F i)}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
local notation "N" => (hostOrder n)
local notation "D₀" => (2*hubQuota w K N)
local notation "ball" => ((D₀+1)^A.X.bound.radius)
local notation "M" => A.X.columnCap

private theorem screen_pairs (τ0 : 0<τ)
    (large : pathScreenCutoff w K χ (pathFreshScale c a) τ≤N) :
    let F := fullGuard N w K D₀ (prepMask w K N)
      (admissionLimit D₀) M A.X.bound.radius
    ∀ x y : Nat, x≤F → y≤F → ((x*y:Nat):Rat)≤(N:Rat)*τ := by
  have p : 0<screenFactor χ (pathFreshScale c a) 1 := by
    have := Nat.pow_pos (by decide : 0<2) (n:=2*χ)
    unfold screenFactor
    omega
  have B := A.frame.guard
  have r := Nat.pow_le_pow_right (by decide : 0<2) (show prepLevel w K N≤
      (2*prepCoeff w K)*((N).log2.log2+1)^10 by rw [Nat.mul_assoc];exact Nat.le_mul_of_pos_left _ (by decide : 0<2))
  have G : GuardScale N w K D₀ (prepMask w K N) (admissionLimit D₀) M A.X.bound.radius
      ((2*prepCoeff w K)*((N).log2.log2+1)^10) :=
    ⟨by rw [Nat.mul_assoc]; exact Nat.mul_pos (by decide : 0<2) B.pos,
      Nat.le_trans B.degree r,Nat.le_trans B.mask r,Nat.le_trans B.rare r,
      Nat.le_trans B.column r,Nat.le_trans B.hub r,by rw [Nat.mul_assoc]; exact Nat.le_trans B.rad (Nat.le_mul_of_pos_left _ (by decide : 0<2))⟩
  have s := (guard_square (v:=N) (H:=2*prepCoeff w K) (j:=10) (Nat.succ_pos _) p τ0 G
    (Nat.max_le.mp large).2).2
  intro F x y l h
  have v0 := Rat.natCast_pos.mpr (show 0<N by unfold hostOrder;omega)
  have u := Rat.mul_le_mul_of_nonneg_right (s _ (by rw [Nat.pow_two];exact Nat.mul_le_mul l h)) (Rat.le_of_lt v0)
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt v0),Rat.mul_comm τ] at u

theorem screen_product (τ0 : 0<τ)
    (large : pathScreenCutoff w K χ (pathFreshScale c a) τ≤N) :
    ((ball*(M+1):Nat):Rat)≤(N:Rat)*τ := by
  have h := guard_parts_big (v:=N) (w:=w) (K:=K) (D:=D₀) (b:=prepMask w K N)
    (a:=admissionLimit D₀) (m:=M) (r:=A.X.bound.radius)
  exact A.screen_pairs τ0 large _ _ (by have := h.2.2.2.2.1;omega) h.2.1

theorem screen_static_products (τ0 : 0<τ)
    (large : pathScreenCutoff w K χ (pathFreshScale c a) τ≤N) :
    ((pathOld w K N M * (M+1):Nat):Rat)≤(N:Rat)*τ ∧
    ((pathSkeleton w K N:Nat):Rat)≤(N:Rat)*τ ∧
    ((M+1:Nat):Rat)≤(N:Rat)*τ ∧
    ((pathOld w K N M:Nat):Rat)≤(N:Rat)*τ := by
  have h := guard_parts_big (v:=N) (w:=w) (K:=K) (D:=D₀) (b:=prepMask w K N)
    (a:=admissionLimit D₀) (m:=M) (r:=A.X.bound.radius)
  have top := A.screen_pairs τ0 large
  let Y := fullGuard N w K D₀ (prepMask w K N) (admissionLimit D₀) M A.X.bound.radius
  have old : pathOld w K N M≤Y := by
    have sm : pathSkeleton w K N ≤ 3*skeletonPerGuest N w K := by
      unfold pathSkeleton skeletonPerGuest;omega
    have q := Nat.mul_le_mul_left M sm
    rw [Nat.mul_left_comm] at q
    unfold pathOld Y fullGuard
    dsimp
    omega
  have sk : pathSkeleton w K N≤Y := by
    unfold Y fullGuard
    dsimp
    unfold pathSkeleton skeletonPerGuest
    omega
  refine ⟨top _ _ old h.2.1,?_,?_,?_⟩
  · simpa only [Nat.mul_one] using top _ 1 sk h.1
  · simpa only [Nat.mul_one] using top _ 1 h.2.1 h.1
  · simpa only [Nat.mul_one] using top _ 1 old h.1

end PathOpening
end BHPT.AtomPrep.Parity
