module
public import BHPT.PathProgramPressureMesh
public import BHPT.PathProgramHostFees

@[expose] public section

namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition Scaffold FamilyAnchorState NativeAnchorRun

variable {c K : Nat} {a μ σ u τ : Rat}
local notation "F" => (pathFloor c a)
local notation "A" => (pathAmp c)
local notation "Z" => (pathPressureTick A F (pathKappa c) a)

def pathPressureDegree (c : Nat) (a : Rat) :=
  8+loadMultiple (PathOpening.oldFullDegreeCap c)+loadMultiple (PathOpening.pathFreshScale c a)

def pathPressureRole (c : Nat) (a : Rat) :=
  let p := pathPressureTick (pathAmp c) (pathFloor c a) (pathKappa c) a
  min p (quote (p/2) (pathPressureDegree c a:Rat))

def pathPressureCut (c : Nat) (a μ : Rat) :=
  slotStructuralTariff (pathAmp c) (pathFloor c a) μ
    ((20*pathPressureTick (pathAmp c) (pathFloor c a) (pathKappa c) a)/2)

local notation "J" => (pathPressureRole c a)
local notation "W" => (windowFactor A F μ)
local notation "P" => (slotTolerance K A F μ ((20*Z)/2))

structure PathPostTicks (c K : Nat) (a μ τ ζ δ π εb : Rat) : Prop where
  run : 0<ζ
  paint : 0<δ
  loss : 0<π
  lookup : 0<εb
  zodiac : ζ≤τ
  few : δ≤ζ/8
  finesse : π≤ζ/8
  toll : δ≤slotTolerance K (pathAmp c) (pathFloor c a) μ
    ((20*pathPressureTick (pathAmp c) (pathFloor c a) (pathKappa c) a)/2)
  reserve : εb≤slotTolerance K (pathAmp c) (pathFloor c a) μ
    ((20*pathPressureTick (pathAmp c) (pathFloor c a) (pathKappa c) a)/2)
  epsilon : ∀ e≤π,0≤e→
    e≤slotTolerance K (pathAmp c) (pathFloor c a) μ
      ((20*pathPressureTick (pathAmp c) (pathFloor c a) (pathKappa c) a)/2) ∧
    μ+rowError K (pathAmp c) (pathFloor c a) δ e+εb≤1 ∧
    roleError K (pathAmp c) (pathFloor c a) δ e εb μ≤pathPressureRole c a ∧
    BulkDemand.publicCap K (pathAmp c) (pathFloor c a) δ e μ≤windowFactor (pathAmp c) (pathFloor c a) μ

set_option maxHeartbeats 2400000 in
theorem choose_path_post_ticks (c0 : 0<c) (a0 : 0<a) (μ0 : 0<μ) (μ1 : μ≤1/2)
    (pre : PathPressureMesh c a σ u τ) : ∃ ζ δ π εb,PathPostTicks c K a μ τ ζ δ π εb := by
  have az := (PathOpening.amp c).1
  have a0' := Rat.le_trans (by decide : (0:Rat)≤1) az
  have f0 := path_floor_pos c0 a0
  have κ0 : 0<pathKappa c := by
    have p := (primary_floor_ranges c0).2.2.2.2.1
    unfold pathKappa prepKappa
    simp only [Rat.div_def]
    exact Rat.mul_pos (Rat.mul_pos (Rat.mul_pos p (Rat.inv_pos.mpr (by decide))) (Rat.inv_pos.mpr (by decide)))
      (Rat.inv_pos.mpr (by decide))
  have t0 := path_pressure_tick_pos az f0 κ0 a0
  have half := Rat.mul_pos t0 (Rat.inv_pos.mpr (by decide : (0:Rat)<2))
  have q := quote_spec half (Rat.natCast_nonneg (a:=pathPressureDegree c a))
  have role : 0<J := (narrow2 t0 q.1).1
  have win := path_window_mesh_spec (K:=K) a0' f0 μ0 μ1 role pre.tiny
  have crit := Rat.mul_pos (Rat.mul_pos (by decide : (0:Rat)<20) t0)
    (Rat.inv_pos.mpr (by decide : (0:Rat)<2))
  have p0 := slotTolerance_pos K a0' f0 μ0 crit
  let z := min P (pathWindowMesh K A F μ J τ)
  have zz := narrow2 p0 win.pos
  let x := z/8
  have x0 : 0<x := Rat.mul_pos zz.1 (Rat.inv_pos.mpr (by decide : (0:Rat)<8))
  have xl : x≤z := by
    have w := Rat.mul_le_mul_of_nonneg_left (by decide +kernel : (8:Rat)⁻¹≤1) (Rat.le_of_lt zz.1)
    rwa [Rat.mul_one] at w
  have xP := Rat.le_trans xl zz.2.1
  have xw := Rat.le_trans xl zz.2.2
  exact ⟨z,x,x,x,⟨zz.1,x0,x0,x0,Rat.le_trans zz.2.2 win.before,Rat.le_refl,Rat.le_refl,xP,xP,
    fun e es e0=>⟨Rat.le_trans es xP,win.paid x xw e (Rat.le_trans es xw) x xw (Rat.le_of_lt x0) e0 (Rat.le_of_lt x0)⟩⟩⟩

theorem path_pressure_role_paid {d p : Rat} {n B : Nat}
    (t0 : 0<Z) (τ0 : 0<τ) (F0 : 0≤W)
    (h : thinFactor (τ/4) W τ≤B) (B0 : B≤n)
    (small : τ≤Z) (degree : d≤J) (pub : p≤W) :
    d*((pathPressureDegree c a:Rat)*(n:Rat))+p*(thinLoad n B:Rat)≤(n:Rat)*Z ∧ d≤Z := by
  have θ0 : 0<Z/2 := Rat.mul_pos t0 (Rat.inv_pos.mpr (by decide : (0:Rat)<2))
  have q := quote_spec θ0 (Rat.natCast_nonneg (a:=pathPressureDegree c a))
  have level := narrow2 t0 q.1
  exact ⟨path_thin_host_bill τ0 F0 h B0 pub (Rat.le_trans degree level.2.2) t0 small,
    Rat.le_trans degree level.2.1⟩

end BHPT.AtomPrep.Parity
