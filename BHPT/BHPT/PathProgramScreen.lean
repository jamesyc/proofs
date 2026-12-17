module
public import BHPT.PhysicalSquaredGuard
public import BHPT.PathProgramFreshInputs
public import BHPT.PathProgramWidths

@[expose] public section

namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary FamilyAnchorState NativeAnchorRun SmallMenu
variable {g n c d h w K k l v D E m b r z χ : Nat} {F : Family g}
    {a ζ ε π τ : Rat}

def pathScreenPrecision (τ : Rat) : Nat := max 5 (natCeil (312/τ))

theorem path_screen_precision (τ0 : 0<τ) :
    5≤pathScreenPrecision τ ∧ 312 ≤ τ*(2:Rat)^pathScreenPrecision τ := by
  have h := (natCeil_between _ (Rat.le_of_lt
    (Rat.mul_pos (by decide : (0:Rat)<312) (Rat.inv_pos.mpr τ0)))).1
  change 312/τ≤_ at h
  have n := Nat.le_trans (Nat.le_max_right 5 (natCeil (312/τ))) (Nat.le_of_lt Nat.lt_two_pow_self)
  have q := Rat.natCast_le_natCast.mpr n
  rw [Rat.natCast_pow,Rat.natCast_ofNat] at q
  have p := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h q) (Rat.le_of_lt τ0)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt τ0),Rat.mul_comm _ τ] at p
  exact ⟨Nat.le_max_left ..,p⟩

def pathScreenCutoff (w K χ C : Nat) (τ : Rat) :=
  max (14*2^(2*χ))
    (bulkGuardCutoff (16*(2*prepCoeff w K)^2) 20 (screenFactor χ C 1) τ)

structure ScreenPackage (v k χ Q m C : Nat) (τ : Rat) : Prop where
  screen : Screen v k χ
  mesh : 4*k*Q≤blockSize v χ
  mask : 4*2^χ*k*C≤v
  debt : (captureCost v k χ m:Rat)≤(v:Rat)*(v:Rat)*τ
  column : ((k+m:Nat):Rat)≤(v:Rat)*τ

private theorem squared_mask {C : Nat} (v0 : 0<v) (τ0 : 0<τ)
    (χ5 : 5≤χ) (expense : 312≤τ*(2:Rat)^χ)
    (large : pathScreenCutoff w K χ C τ≤v)
    (q : D≤skeletonPerGuest v w K)
    (R : GuardScale v w K D b E m r (prepLevel w K v)) :
    ScreenPackage v (pathPanel D b r) χ D m C τ := by
  let H := 2*prepCoeff w K
  let Z := prepLevel w K v
  let F := max D b
  let L := screenFactor χ C 1
  let T := F+2*(F+1)^r
  have wide : GuardScale v w K F F E m r (H*(v.log2.log2+1)^10) := by
    have p : 0<Z := R.pos
    have d : D+1≤2^Z := R.degree
    have g : b≤2^Z := R.mask
    have x := Nat.pow_le_pow_right (n:=2) (by decide) (show Z+1≤2*Z by omega)
    rw [Nat.pow_succ] at x
    have a2 : 2^Z≤2^(2*Z) := by omega
    change GuardScale v w K F F E m r (2*prepCoeff w K*(v.log2.log2+1)^10)
    rw [Nat.mul_assoc]
    change GuardScale v w K (max D b) (max D b) E m r (2*Z)
    exact ⟨by omega,by omega,by omega,Nat.le_trans R.rare a2,Nat.le_trans R.column a2,
      Nat.le_trans R.hub a2,Nat.le_trans R.rad (by omega)⟩
  obtain ⟨room,size⟩ := Nat.max_le.mp large
  have lp : 0<L := by
    have := Nat.pow_pos (by decide : 0<2) (n:=2*χ)
    unfold L screenFactor
    omega
  obtain ⟨screen,mesh,mask,cost,_,vals⟩ := fixed_screens (H:=H) (j:=10)
    v0 lp τ0 wide size χ5 room (Nat.le_refl (screenFactor χ C 1)) q
  have le : pathPanel D b r≤(F+1)^r+T :=
    Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_max_left D b) 1) r) _
  have h : Screen v (pathPanel D b r) χ :=
    ⟨χ5,Nat.le_trans le screen.width,room⟩
  have debt := capture_scaled v (pathPanel D b r) χ m h
    (Nat.le_trans (Nat.mul_le_mul_right _ le) cost)
  refine ⟨h,Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)) mesh,
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)) mask,?_,?_⟩
  · have f := Rat.natCast_le_natCast.mpr debt
    rw [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat,Rat.natCast_mul,
      Rat.natCast_mul,Rat.natCast_ofNat] at f
    apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (by decide : (0:Rat)<2) (n:=χ))
    apply Rat.le_trans f
    have k := Rat.mul_le_mul_of_nonneg_right expense
      (Rat.mul_nonneg (Rat.natCast_nonneg (a:=v)) (Rat.natCast_nonneg (a:=v)))
    grind only
  · have sq : pathPanel D b r + m ≤ fullGuard v w K F F E m r ^ 2 := by
      have u := guard_parts_big (v:=v) (w:=w) (K:=K) (D:=F) (b:=F) (a:=E) (m:=m) (r:=r)
      rw [Nat.pow_two]
      apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ u.1)
      have a1 := Nat.le_mul_of_pos_right m (show 0<skeletonPerGuest v w K by
        unfold skeletonPerGuest;omega)
      unfold T at le
      unfold fullGuard
      dsimp
      omega
    have z := Rat.mul_le_mul_of_nonneg_right (vals _ sq) (Rat.natCast_nonneg (a:=v))
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr v0)),Rat.mul_comm τ] at z

namespace PathOpening
variable {U : Orders c d h} {P : (i : Fin g)→BarePacking (F i)}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
local notation "N" => (hostOrder n)
local notation "D₀" => (2*hubQuota w K N)
local notation "Win" => (pathPanel D₀ (prepMask w K N) A.X.bound.radius)

theorem screen_package (τ0 : 0<τ) (χ5 : 5≤χ) (expense : 312≤τ*(2:Rat)^χ)
    (large : pathScreenCutoff w K χ (pathFreshScale c a) τ≤N) :
    ScreenPackage N Win χ D₀ A.X.columnCap (pathFreshScale c a) τ :=
  squared_mask (Nat.succ_pos _) τ0 χ5 expense large
    (by unfold skeletonPerGuest;omega) A.frame.guard

end PathOpening
end BHPT.AtomPrep.Parity
