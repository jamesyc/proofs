module
public import BHPT.PathProgramUnifiedPost

@[expose] public section
namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition Scaffold FamilyAnchorState NativeAnchorRun

variable {c K : Nat} {a σ u τ z μ ζ δ π εb : Rat}
local notation "F" => (pathFloor c a)
local notation "A" => (pathAmp c)
local notation "Z" => (pathPressureTick A F (pathKappa c) a)
local notation "W" => (windowFactor A F μ)
local notation "P" => (slotTolerance K A F μ ((20*Z)/2))
local notation "D" => (slotTolerance K A F μ (a/16))

def unifiedZodiac (c K : Nat) (a μ τ : Rat) : Rat :=
  let fRat := pathFloor c a
  let aRat := pathAmp c
  let zRat := pathPressureTick aRat fRat (pathKappa c) a
  let pRat := slotTolerance K aRat fRat μ ((20*zRat)/2)
  let dRat := slotTolerance K aRat fRat μ (a/16)
  let goal := min (pathPressureRole c a) (min τ (pathDegreeRoleTarget a))
  min (min pRat dRat) (pathWindowMesh K aRat fRat μ goal τ)

def unifiedPostTick (c K : Nat) (a μ τ : Rat) : Rat := unifiedZodiac c K a μ τ / 8

set_option maxHeartbeats 2400000 in
theorem concrete_unified_post (c0 : 0<c) (a0 : 0<a) (μ0 : 0<μ) (μ1 : μ≤1/2)
    (pre : PathUnifiedMesh c a z σ u τ) : PathUnifiedPost c K a μ τ
      (unifiedZodiac c K a μ τ) (unifiedPostTick c K a μ τ)
      (unifiedPostTick c K a μ τ) (unifiedPostTick c K a μ τ) := by
  have az := (PathOpening.amp c).1
  have a0' := Rat.le_trans (by decide : (0:Rat)≤1) az
  have f0 := path_floor_pos c0 a0
  have t0 : 0<Z := by have := pre.pressure.tiny; have := pre.pressure.host; grind only
  have half := Rat.mul_pos t0 (Rat.inv_pos.mpr (by decide : (0:Rat)<2))
  have q := quote_spec half (Rat.natCast_nonneg (a:=pathPressureDegree c a))
  have role : 0<pathPressureRole c a := (narrow2 t0 q.1).1
  obtain ⟨tr0,trt,trd⟩ := narrow2 pre.pressure.tiny pre.degree.role
  obtain ⟨r0,rp,rt⟩ := narrow2 role tr0
  have win := path_window_mesh_spec (K:=K) a0' f0 μ0 μ1 r0 pre.pressure.tiny
  have crit := Rat.mul_pos (Rat.mul_pos (by decide : (0:Rat)<20) t0)
    (Rat.inv_pos.mpr (by decide : (0:Rat)<2))
  have p0 := slotTolerance_pos K a0' f0 μ0 crit
  have d0 := slotTolerance_pos K a0' f0 μ0 (Rat.mul_pos a0 (Rat.inv_pos.mpr (by decide : (0:Rat)<16)))
  obtain ⟨h0,hp,hd⟩ := narrow2 p0 d0
  obtain ⟨zz,zh,zw⟩ := narrow2 h0 win.pos
  have x0 := Rat.mul_pos zz (Rat.inv_pos.mpr (by decide : (0:Rat)<8))
  have xs := Rat.mul_le_mul_of_nonneg_left (by decide +kernel : (8:Rat)⁻¹≤1) (Rat.le_of_lt zz)
  rw [Rat.mul_one] at xs
  have xP := Rat.le_trans xs (Rat.le_trans zh hp)
  have xD := Rat.le_trans xs (Rat.le_trans zh hd)
  have xw := Rat.le_trans xs zw
  have paid := fun e es e0=>win.paid _ xw e (Rat.le_trans es xw) _ xw (Rat.le_of_lt x0) e0 (Rat.le_of_lt x0)
  refine ⟨⟨zz,x0,x0,x0,Rat.le_trans zw win.before,Rat.le_refl,Rat.le_refl,xP,xP,?_⟩,
    xD,xD,xD,?_⟩
  · intro e es e0
    have m := paid e es e0
    exact ⟨Rat.le_trans es xP,m.1,Rat.le_trans m.2.1 rp,m.2.2⟩
  intro e es e0
  have m := Rat.le_trans (paid e es e0).2.1 rt
  exact ⟨Rat.le_trans m trt,Rat.le_trans m trd⟩

end BHPT.AtomPrep.Parity
