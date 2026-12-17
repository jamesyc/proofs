module
public import BHPT.PathProgramUnifiedCutoff

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathUnifiedSetup
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments FrozenHubCopies
open AtomDecomposition Scaffold FamilyAnchorState NativeAnchorRun PathOpening Binary RawThin BulkSnapshot ParityOrientation
variable {c h n g : Nat} {U : Orders c (pathSeed c) h} {goal : Rat} (X : PathUnifiedSetup U goal)
    {F : Family g} {P : (i : Fin g)→BarePacking (F i)} (s : NormalStock n F)
    (stock : hostBudget n≤162*c*bareStock F P) (fine : pathTiltSeed c≤h)
    (Y : X.Ready n)
local notation "N" => (hostOrder n)
local notation "τ0" => X.pre.pressure.tiny
local notation "a0" => X.prices.apos
local notation "c0" => X.base
local notation "l0" => X.sizes.lpos
local notation "Factor" => (windowFactor (pathAmp c) (pathFloor c X.a) (1/2))

theorem factor : 0≤Factor :=
  (path_window_mesh_spec (K:=X.K) (Rat.le_trans (by decide) (amp c).1)
    (path_floor_pos c0 a0) (by decide +kernel : (0:Rat)<1/2) Rat.le_refl τ0 τ0).factor

include Y in
theorem log : 16≤(N).log2 :=
  (Nat.le_log2 (Nat.ne_of_gt (Nat.succ_pos _))).mpr
    (path_native_cut Y.native _ (by simp [pathNativeCuts]))

include Y in
theorem long : X.L≤N := path_native_cut Y.native _ (by simp [pathNativeCuts])

include Y in
theorem host : 3≤X.z*(N:Rat) := by
  have h := (path_degree_cutoff X.w X.K c a0 Y.degree).2.2
  have t := Rat.mul_le_mul_of_nonneg_right X.prices.order (Rat.natCast_nonneg (a:=N))
  exact Rat.le_trans (by decide : (3:Rat)≤16) (Rat.le_trans h t)

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

structure Draw where
  A : PathOpening U P n X.w X.K X.l X.k (primaryMax c) X.ζ X.u X.π
  G : PColorScale
  prices : PathPrices U n X.a X.ζ G
  master : A.Master s c0 stock Y.fill fine prices l0 (X.log Y)
    (fun _ _=>true) A.noSpine (A.quotaRate X.a) Y.area X.δ

theorem draw : Nonempty (X.Draw s stock fine Y) := by
  have p := X.post.pressure
  have i := X.pre.invoices X.post c0 a0
  obtain ⟨A⟩ := path_opening U X.pre.pressure.pin p.loss s c0 X.sizes.stock l0 X.sizes.kpos
    X.sizes.atoms stock Y.start
  have aa := X.prices.stock
  obtain ⟨G,prices⟩ := path_color_choice U c0 A.big a0 (by have := a0; grind only) p.run i.2.2.1
  obtain ⟨m⟩ := A.master_exists s c0 a0 stock Y.fill fine prices l0 (X.log Y)
    (fun _ _=>true) A.noSpine (A.quotaRate X.a) Y.area
    (path_native_cut Y.native _ (by simp [pathNativeCuts])) Y.rank X.sizes.samples Y.sampler Y.hooks
    p.run p.paint p.few p.finesse (A.rate_bounds prices a0 X.prices.small)
  exact ⟨⟨A,G,prices,m⟩⟩

variable (D : X.Draw s stock fine Y)
local notation "R" => (D.A.native_rails D.prices s l0 τ0 X.factor X.L X.sizes.thin X.sizes.native
  Y.native (topCut X.w X.K N))
local notation "D₀" => (2*hubQuota X.w X.K N)

theorem wide : D.A.WideRails X.L X.χ X.a X.τ := by
  have r := (paid_guard_parts (H:=prepCoeff X.w X.K) (j:=10) (Nat.succ_pos _)
    (R).Lpos τ0 D.A.frame.guard Y.fence).1
  have b : (D₀+1)^D.A.X.bound.radius≤railFence N X.w X.K D₀ D.A.X.bound.radius :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact D.A.native_wide_rails R X.sizes.chi (Nat.max_le.mp Y.screen).1 (X.long Y)
    X.sizes.wide X.sizes.precision (Nat.le_trans (Nat.mul_le_mul_right X.L b) r)
end BHPT.AtomPrep.Parity.PathUnifiedSetup
