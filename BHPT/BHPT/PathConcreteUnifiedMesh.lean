module
public import BHPT.PathProgramUnifiedMesh
public import BHPT.PathConcretePressure

@[expose] public section
namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition Scaffold FamilyAnchorState NativeAnchorRun

variable {c : Nat} {a σ u τ x t z : Rat}
local notation "F" => (pathFloor c a)
local notation "C" => (pathChart c a)
local notation "A" => (pathAmp c)
local notation "Q" => (quoteFactor C A)

def unifiedPin (c : Nat) (a : Rat) :=
  min (min (pressurePin c a) (quote (slotBankCap (a/8) (pathFloor c a))
    (8+6*quoteFactor (pathChart c a) (pathAmp c)))) (a/24)

def unifiedTiny (c : Nat) (a z : Rat) :=
  let u := unifiedPin c a
  min (min (pathDegreeTick c a (pressureTiny c a)) (quote z (10+114*(pathFloor c a)⁻¹)))
    (min u (pathMesh c a u u))

set_option maxHeartbeats 1600000 in
theorem concrete_unified_mesh (c0 : 0<c) (a0 : 0<a) (z0 : 0<z) :
    PathUnifiedMesh c a z (pressureSigma c a) (unifiedPin c a) (unifiedTiny c a z) := by
  let u' := pressurePin c a
  have P := concrete_pressure_mesh c0 a0
  have f0 := path_floor_pos c0 a0
  have fi := Rat.le_of_lt (Rat.inv_pos.mpr f0)
  have C0 : 0≤C := Rat.add_nonneg (by decide) fi
  have Q0 := quote_factor_nonneg C0 (Rat.le_trans (by decide) (PathOpening.amp c).1)
  have h0 : 0<slotBankCap (a/8) F :=
    Rat.mul_pos (Rat.mul_pos (Rat.mul_pos a0 (Rat.inv_pos.mpr (by decide))) f0) (Rat.inv_pos.mpr (by decide))
  have pay := quote_spec h0 (show 0≤8+6*Q by grind only)
  have a24 : 0<a/24 := Rat.mul_pos a0 (Rat.inv_pos.mpr (by decide))
  obtain ⟨j0,ju,jp⟩ := narrow2 P.pin pay.1
  obtain ⟨u0,uj,ua⟩ := narrow2 j0 a24
  let u := min (min u' (quote (slotBankCap (a/8) F) (8+6*Q))) (a/24)
  have pu : u≤u' := Rat.le_trans uj ju
  have u1 := Rat.le_trans pu (Rat.le_trans P.largest P.one)
  have spec := path_mesh_spec c0 a0 u0 u1 u0
  have D := path_degree_ticks c c0 a0 P.tiny
  have mp := quote_spec z0 (show 0≤10+114*F⁻¹ by grind only)
  obtain ⟨v0,vd,vg⟩ := narrow2 D.pos mp.1
  obtain ⟨h1,hu,hp⟩ := narrow2 u0 spec.pos
  obtain ⟨t0,tv,th⟩ := narrow2 v0 h1
  have td := Rat.le_trans tv vd
  have tt := Rat.le_trans td D.before
  have tu := Rat.le_trans th hu
  have D' : PathDegreeTicks c a _ _ := ⟨t0,Rat.le_refl,D.role,D.weight,D.amp,D.host,
    fun y h=>D.budget y (Rat.le_trans h td)⟩
  refine ⟨P.narrow c0 a0 u0 pu t0 tt (Rat.le_trans th hp),ua,tu,D',?_,?_⟩
  · change u+6*u+(u+6*(unifiedTiny c a z*Q))≤_
    have tU : unifiedTiny c a z≤u := tu
    have r := Rat.mul_le_mul_of_nonneg_right tU Q0
    have b := pay.2.2 u (Rat.le_trans uj jp)
    grind only
  intro δ dt e et η ht
  have tg : unifiedTiny c a z≤quote z (10+114*F⁻¹) := Rat.le_trans tv vg
  have b := mp.2.2 _ tg
  have h := Rat.mul_le_mul_of_nonneg_right et fi
  unfold BulkBoard.meterGap BulkBoard.markError
  rw [Rat.div_def]
  grind only
end BHPT.AtomPrep.Parity
