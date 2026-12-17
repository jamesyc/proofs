module
public import BHPT.PathProgramPriorTuples
public import BHPT.PathProgramPriorGuard
public import BHPT.PathCaseAOriginalSeed

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
local notation "N" => (hostOrder n)
local notation "r" => A.X.bound.radius
local notation "D₀" => (2*hubQuota w K N)
local notation "K₀" => (max D₀ (prepMask w K N))
local notation "C₀" => (pathGuardCoeff w K)

/-- The earlier masks use the larger of roster degree and palette width,
rather than silently equating those two independent quantities. -/
theorem prior_bulk_sizes :
    BulkSizes N C₀ 20 D₀ (K₀+2*(K₀+1)^r) r 0 0 := by
  let z := prepLevel w K N
  let q := 2^z
  have z0 : 0<z := A.frame.guard.pos
  have q2 : 2≤q := by simpa [q] using Nat.pow_le_pow_right (n:=2) (by decide) z0
  have deg : D₀+1≤q := A.frame.guard.degree
  have mask : prepMask w K N≤q := A.frame.guard.mask
  have rad : r≤z := A.frame.guard.rad
  have cap : K₀≤q := Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_succ _) deg,mask⟩
  have cap2 : K₀+1≤2^(2*z) := by
    rw [Nat.mul_comm 2 z,Nat.pow_mul,Nat.pow_two]
    change K₀+1≤q*q
    have t := Nat.mul_le_mul_left q q2
    omega
  have near : (K₀+1)^r≤2^(2*z*z) := by
    rw [Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left cap2 _) (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) rad)
  have t : C₀*((N).log2.log2+1)^20=128*z^2 := by
    unfold z prepLevel pathGuardCoeff mergeLogDepth
    rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,show 10*2=20 from rfl,
      ←Nat.mul_assoc 8 (4^2),Nat.mul_assoc 128]
  have zs : z≤z^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ z0
  have z2 : 1≤z^2 := Nat.le_trans z0 zs
  have h : z≤2*z*z := by rw [Nat.mul_assoc,←Nat.pow_two];omega
  have cap' := Nat.le_trans cap (Nat.pow_le_pow_right (by decide : 0<2) h)
  have w := Nat.add_le_add cap' (Nat.mul_le_mul_left 2 near)
  have v : K₀+2*(K₀+1)^r≤2^(128*z^2) := by
    apply Nat.le_trans w
    apply Nat.le_trans (show 2^(2*z*z)+2*2^(2*z*z)≤4*2^(2*z*z) by omega)
    rw [show 4=2^2 from rfl,←Nat.pow_add,Nat.mul_assoc,←Nat.pow_two]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have big : z≤128*z^2 := by omega
  refine ⟨?_,?_,?_,?_,?_⟩ <;> rw [t]
  · exact Nat.le_trans deg (Nat.pow_le_pow_right (by decide) big)
  · exact Nat.le_trans v (Nat.le_add_right ..)
  · exact Nat.le_trans rad big
  · exact Nat.zero_le _
  · omega

variable (s : NormalStock n F) (c0 : 0<c) (stock : hostBudget n≤162*c*bareStock F P)
    (cut : pathFillCutoff w K c≤hostOrder n) (fine : pathTiltSeed c≤h)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (prices : PathPrices U n a ζ G)
local notation "Cat" => (A.priorCatalogue s c0 stock cut fine B T prices)

theorem prior_window {δ e εb μ : Rat}
    (st : BulkStatus (hostOrder n) g) (σ : BulkTape (hostOrder n) g 5)
    (sample : (Cat).Sample st σ δ e)
    (big : bulkTestCutoff K 5 C₀ 20 (pathAmp c) (pathFloor c a) εb≤N)
    (e0 : 0≤e) (eB : 0<εb) (μ0 : 0<μ) 
    (δ0 : 0≤δ)
    (slack : μ+rowError K (pathAmp c) (pathFloor c a) δ e+εb≤1) :
    BulkWindow Cat st σ δ e εb μ := by
  have bounds : ∃ b j n d, bulkTestCutoff K 5 b j (pathAmp c) G.jointFloor εb≤N ∧
      BulkSizes N b j D₀ (K₀+2*(K₀+1)^r) r n d := by
    exact ⟨C₀,20,0,0,prices.floor.symm ▸ big,A.prior_bulk_sizes⟩
  have raw : 0≤rowError K (pathAmp c) (pathFloor c a) δ e :=
    Rat.add_nonneg (Rat.mul_nonneg (by decide) δ0)
      (Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg Rat.natCast_nonneg e0))
  exact ⟨bounds,sample,e0,(amp c).1,eB,μ0,prices.floor.symm ▸ raw,prices.floor.symm ▸ slack⟩

theorem prior_window_native {δ εb μ : Rat}
    (M : BulkSelection (A.offer c0 B T))
    (sample : (Cat).Sample (BulkGauge.state (T.bulkPaint A.Z.steps B.scale) M.d M.k M.ω) M.σ δ A.Z.loss)
    (big : bulkTestCutoff K 5 C₀ 20 (pathAmp c) (pathFloor c a) εb≤N)
    (eB : 0<εb) (μ0 : 0<μ) (δ0 : 0≤δ)
    (slack : μ+rowError K (pathAmp c) (pathFloor c a) δ A.Z.loss+εb≤1) :
    BulkWindow Cat (FrozenHubCopies.actualState (M.namedStock (show (A.offer c0 B T).mask=
      A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl))) M.σ δ A.Z.loss εb μ :=
  A.prior_window s c0 stock cut fine B T prices _ M.σ ((M.path_named_state rfl).symm ▸ sample)
    big A.Z.loss_pos eB μ0 δ0 slack

end BHPT.AtomPrep.Parity.PathOpening
