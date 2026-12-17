module
public import BHPT.PathProgramPressurePostMesh
public import BHPT.PathProgramDegreeTicks
public import BHPT.PathProgramPaidMeter

@[expose] public section

/-! One set of pre-atom tolerances for the signed arrival, residual degree,
    pin, and marked census. The old pressure choices may be narrowed without
    reselecting their outer arrival tolerance. -/
namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition Scaffold FamilyAnchorState NativeAnchorRun

variable {c : Nat} {a σ u τ x t z : Rat}
local notation "F" => (pathFloor c a)
local notation "C" => (pathChart c a)
local notation "A" => (pathAmp c)
local notation "Q" => (quoteFactor C A)

private theorem narrower_product {x y k r : Rat} (x0 : 0≤x) (xy : x≤y) (r0 : 0≤r)
    (wide : y*k≤r) : x*k≤r := by
  by_cases h : 0≤k
  · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right xy h) wide
  · have q := Rat.mul_le_mul_of_nonneg_left (show k≤0 by grind) x0
    rw [Rat.mul_zero] at q
    exact Rat.le_trans q r0

theorem PathPressureMesh.narrow (P : PathPressureMesh c a σ u τ)
    (c0 : 0<c) (a0 : 0<a) (x0 : 0<x) (xu : x≤u) (t0 : 0<t) (tτ : t≤τ)
    (mesh : t≤pathMesh c a x x) : PathPressureMesh c a σ x t := by
  have f0 := path_floor_pos c0 a0
  have C0 : 0≤C := Rat.add_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr f0))
  have Q0 := quote_factor_nonneg C0 (Rat.le_trans (by decide) (PathOpening.amp c).1)
  have b := Rat.le_of_lt P.scalar
  have l : priorLinkRate x C≤σ := narrower_product (Rat.le_of_lt x0) xu b P.link
  have y := Rat.mul_le_mul_of_nonneg_right tτ Q0
  have r := Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos a0 a0) (Rat.inv_pos.mpr (by decide : (0:Rat)<8)))
  refine ⟨P.scalar,P.one,x0,t0,Rat.le_trans tτ P.tau,Rat.le_trans xu P.largest,
    narrower_product (Rat.le_of_lt t0) tτ b P.beta,l,P.total,Rat.le_trans tτ P.host,
    narrower_product (Rat.le_of_lt t0) tτ (by decide +kernel) P.rowRoom,?_,mesh,
    narrower_product (Rat.le_of_lt t0) tτ r P.interior⟩
  exact Rat.le_trans (by grind only) P.report

structure PathUnifiedMesh (c : Nat) (a z σ u τ : Rat) : Prop where
  pressure : PathPressureMesh c a σ u τ
  small : u≤a/24
  before : τ≤u
  degree : PathDegreeTicks c a τ τ
  bank : u+6*u+(u+6*(τ*quoteFactor (pathChart c a) (pathAmp c)))≤slotBankCap (a/8) (pathFloor c a)
  gap : ∀ δ≤τ, ∀ e≤τ, ∀ η≤τ, BulkBoard.meterGap τ (12*τ) (pathFloor c a) δ e η≤z

set_option maxHeartbeats 1600000 in
theorem choose_path_unified_mesh (c0 : 0<c) (a0 : 0<a) (z0 : 0<z) :
    ∃ σ u τ, PathUnifiedMesh c a z σ u τ := by
  obtain ⟨s,u',t',P⟩ := choose_path_pressure_mesh c0 a0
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
  refine ⟨s,u,_,P.narrow c0 a0 u0 pu t0 tt (Rat.le_trans th hp),ua,tu,D',?_,?_⟩
  · have r := Rat.mul_le_mul_of_nonneg_right tu Q0
    have b := pay.2.2 u (Rat.le_trans uj jp)
    grind only
  intro δ dt e et η ht
  have b := mp.2.2 _ (Rat.le_trans tv vg)
  have h := Rat.mul_le_mul_of_nonneg_right et fi
  unfold BulkBoard.meterGap BulkBoard.markError
  rw [Rat.div_def]
  grind only
end BHPT.AtomPrep.Parity
