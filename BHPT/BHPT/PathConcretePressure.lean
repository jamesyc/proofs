module
public import BHPT.PathProgramPressureMesh

@[expose] public section

namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition Scaffold FamilyAnchorState NativeAnchorRun

variable {c : Nat} {a : Rat}
local notation "F" => (pathFloor c a)
local notation "C" => (pathChart c a)
local notation "A" => (pathAmp c)
local notation "H" => (primaryMax c)
local notation "L" => (pathEnvelope c)
local notation "Z" => (pathPressureTick A F (pathKappa c) a)
local notation "Bank" => (slotBankCap (20*Z) F)
local notation "Slope" => (pathArrivalSlope H A C F L (PathOpening.pathFreshScale c a))
local notation "Interior" => (3+4*((2*A^2+4)*(F⁻¹*F⁻¹)))

/-- The arithmetic tolerance for the actual arrival debit. -/
def pressureSigma (c : Nat) (a : Rat) : Rat :=
  min 1 (quote (a*a/8) (max 0 (pathArrivalSlope (primaryMax c) (pathAmp c)
    (pathChart c a) (pathFloor c a) (pathEnvelope c) (PathOpening.pathFreshScale c a))))

def pressurePin (c : Nat) (a : Rat) : Rat :=
  min (pressureSigma c a) (quote (slotBankCap (20*pathPressureTick (pathAmp c)
    (pathFloor c a) (pathKappa c) a) (pathFloor c a)) (8+6*quoteFactor (pathChart c a) (pathAmp c)))

def pressureTiny (c : Nat) (a : Rat) : Rat :=
  let σ := pressureSigma c a
  let u := pressurePin c a
  let fRat := pathFloor c a
  let cRat := pathChart c a
  let aRat := pathAmp c
  min (min (min u (pathMesh c a u u)) (min (quote σ (Price.rowSlope cRat)) (quote (1/2) (Price.rowCap cRat))))
    (min (pathPressureTick aRat fRat (pathKappa c) a) (quote (a*a/8) (3+4*((2*aRat^2+4)*(fRat⁻¹*fRat⁻¹)))))

set_option maxHeartbeats 3000000 in
theorem concrete_pressure_mesh (c0 : 0<c) (a0 : 0<a) :
    PathPressureMesh c a (pressureSigma c a) (pressurePin c a) (pressureTiny c a) := by
  have f0 := path_floor_pos c0 a0
  have a1 := (PathOpening.amp c).1
  have az := Rat.le_trans (by decide : (0:Rat)≤1) a1
  have fi := Rat.le_of_lt (Rat.inv_pos.mpr f0)
  have C0 : 0≤C := Rat.add_nonneg (by decide) fi
  have κ0 : 0<pathKappa c := by
    unfold pathKappa prepKappa
    simp only [Rat.div_def]
    have p := (primary_floor_ranges c0).2.2.2.2.1
    exact Rat.mul_pos (Rat.mul_pos (Rat.mul_pos p (Rat.inv_pos.mpr (by decide))) (Rat.inv_pos.mpr (by decide)))
      (Rat.inv_pos.mpr (by decide))
  have t0 := path_pressure_tick_pos a1 f0 κ0 a0
  have S0 : 0<Bank := by
    unfold slotBankCap
    simp only [Rat.div_def]
    exact Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by decide) t0) f0) (Rat.inv_pos.mpr (by decide))
  have eta0 : 0<a*a/8 := Rat.mul_pos (Rat.mul_pos a0 a0) (Rat.inv_pos.mpr (by decide : (0:Rat)<8))
  have M0 : 0≤max 0 Slope := by rw [Rat.max_def];split <;> grind only
  have M1 : Slope≤max 0 Slope := by rw [Rat.max_def];split <;> grind only
  have aspec := quote_spec eta0 M0
  let σ := min 1 (quote (a*a/8) (max 0 Slope))
  obtain ⟨s0,s1,sA⟩ := narrow2 (by decide : (0:Rat)<1) aspec.1
  have as : Slope*σ≤a*a/8 := by
    have x := Rat.mul_le_mul_of_nonneg_right M1 (Rat.le_of_lt s0)
    exact Rat.le_trans x (by rw [Rat.mul_comm];exact aspec.2.2 _ sA)
  have Q0 := quote_factor_nonneg C0 az
  have cap0 : 0≤8+6*quoteFactor C A := Rat.add_nonneg (by decide) (Rat.mul_nonneg (by decide) Q0)
  have bank := quote_spec S0 cap0
  let u := min σ (quote Bank (8+6*quoteFactor C A))
  obtain ⟨u0,us,ub⟩ := narrow2 s0 bank.1
  have uu : u≤1 := Rat.le_trans us s1
  have mesh := path_mesh_spec c0 a0 u0 uu u0
  have r := Price.row_pos C0
  have beta := quote_spec s0 (Rat.le_of_lt r.1)
  have line := quote_spec (show (0:Rat)<1/2 by decide +kernel) (Rat.le_of_lt r.2)
  have I0 : 0≤Interior := Rat.add_nonneg (by decide)
    (Rat.mul_nonneg (by decide) (Rat.mul_nonneg
      (Rat.add_nonneg (Rat.mul_nonneg (by decide) (Rat.pow_nonneg az)) (by decide))
      (Rat.mul_nonneg fi fi)))
  have interior := quote_spec eta0 I0
  obtain ⟨x0,xu,xm⟩ := narrow2 u0 mesh.pos
  obtain ⟨y0,yb,yl⟩ := narrow2 beta.1 line.1
  obtain ⟨z0,zh,zi⟩ := narrow2 t0 interior.1
  obtain ⟨v0,vx,vy⟩ := narrow2 x0 y0
  obtain ⟨τ0,τv,τz⟩ := narrow2 v0 z0
  have tu := Rat.le_trans (Rat.le_trans τv vx) xu
  have tm := Rat.le_trans (Rat.le_trans τv vx) xm
  have proveU : priorLinkRate u C≤u := by
    have d : (1:Rat)≤800*(1+priorOldScale C) := by
      have p := Rat.pow_nonneg (n:=4) C0
      have q := Rat.mul_nonneg C0 C0
      unfold priorOldScale
      grind only
    have den : 0<800*(1+priorOldScale C) := Rat.lt_of_le_of_ne (Rat.le_trans (by decide) d)
      (by intro z;rw [←z] at d;exact (by decide : ¬(1:Rat)≤0) d)
    apply Rat.le_of_mul_le_mul_right _ den
    rw [priorLinkRate,Rat.div_mul_cancel (Rat.ne_of_gt den)]
    have t := Rat.mul_le_mul_of_nonneg_left d (Rat.le_of_lt u0)
    rwa [Rat.mul_one] at t
  refine ⟨s0,s1,u0,τ0,Rat.le_trans tu us,us,
    beta.2.2 _ (Rat.le_trans (Rat.le_trans τv vy) yb),Rat.le_trans proveU us,as,
    Rat.le_trans τz zh,line.2.2 _ (Rat.le_trans (Rat.le_trans τv vy) yl),?_,tm,
    interior.2.2 _ (Rat.le_trans τz zi)⟩
  change u+6*u+(u+6*(pressureTiny c a*quoteFactor C A))≤Bank
  have tU : pressureTiny c a≤u := tu
  have p := Rat.mul_le_mul_of_nonneg_right tU Q0
  have q := Rat.mul_le_mul_of_nonneg_left p (by decide : (0:Rat)≤6)
  have xb : u≤quote Bank (8+6*quoteFactor C A) := ub
  have b := bank.2.2 u xb
  exact Rat.le_trans (rat_add_le Rat.le_refl (rat_add_le Rat.le_refl q)) (by
    exact Rat.le_trans (by grind only) b)

end BHPT.AtomPrep.Parity
