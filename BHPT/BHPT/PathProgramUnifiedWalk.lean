module
public import BHPT.PathProgramUnifiedDraw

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
variable (D : X.Draw s stock fine Y)
local notation "R" => (D.A.native_rails D.prices s l0 τ0 X.factor X.L X.sizes.thin X.sizes.native
  Y.native (topCut X.w X.K N))
local notation "D₀" => (2*hubQuota X.w X.K N)
local notation "B" => (D.master.bank)
local notation "T" => (D.A.markedTargets c0 Y.fill s stock fine D.prices Y.area B)
local notation "Q" => (D.master.trace)
local notation "P₀" => (X.pre.invoices X.post c0 a0)
local notation "pt" => (P₀).2.2.2.2.2.2.1
local notation "dt" => (P₀).2.2.2.2.2.1
local notation "t1" => (Rat.le_trans X.pre.pressure.tau X.pre.pressure.one)
local notation "d1" => (Rat.le_trans dt t1)
local notation "e1" => (Rat.le_trans D.A.frame.tape.loss (Rat.le_trans pt t1))
local notation "p0" => (X.post.pressure)
local notation "u0" => (X.pre.pressure.pin)
set_option quotPrecheck false
local notation "μ0" => (show (0:Rat)<1/2 by decide +kernel)
local notation "S₀" => (D.A.screen_package τ0 X.sizes.chi (Rat.le_trans (by decide) X.sizes.precision) Y.screen)
local notation "S₁" => (X.wide s stock fine Y D)
local notation "pair" => (topCut X.w X.K N)
local notation "args" => (fun (_ : Fin g) (_ : Fin N)=>true)
set_option maxRecDepth 10000
set_option maxHeartbeats 9000000
set_option Elab.async false

theorem pi_zeta : X.π≤X.ζ := by
  have := X.post.pressure.finesse
  have := X.post.pressure.run
  grind only

theorem k_two : 2≤X.k := Nat.le_trans (by omega : 2≤3*X.K+16) X.sizes.samples

noncomputable def walk :=
  Classical.choice (D.A.master_settle_wide s c0 stock Y.fill fine B T D.prices l0 (X.log Y)
    args D.A.noSpine (D.A.quotaRate X.a) Q R (P₀).1 d1 e1 a0 τ0 u0 S₀ S₁
    (p0).run X.pi_zeta (Rat.le_of_lt (p0).paint) X.k_two D.A.path_pair_positive dt pt
    X.pre.pressure.rowRoom
    (D.A.incoming_paid c0 D.prices B (P₀).2.2.2.2.2.2.2
      (Rat.le_trans dt X.pre.pressure.pinMesh)
      (Rat.le_trans (p0).zodiac X.pre.pressure.pinMesh)
      (Rat.le_trans pt X.pre.pressure.pinMesh))
    (p0).lookup μ0 ((p0).epsilon _ D.A.frame.tape.loss D.A.Z.loss_pos).2.1)

end BHPT.AtomPrep.Parity.PathUnifiedSetup
