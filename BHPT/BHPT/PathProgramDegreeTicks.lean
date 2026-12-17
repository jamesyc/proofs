module
public import BHPT.PathProgramDegreeScreenFee
public import BHPT.PathCaseASourceFinite

@[expose] public section

/-! Pre-atom constants for the signed P1 degree budget. A smaller
common tick always works. Only the separate role concentration tick
depends on the later atom bound. -/
namespace BHPT.AtomPrep.Parity
open Coins Nibble Binary PinMerge TerminalMoments Decomp.Stage AtomDecomposition.Scaffold PathOpening

def pathDegreeWeight (a : Rat) := natCeil (80/a)+1
def pathDegreeAmp (c : Nat) := natCeil (pathAmp c)+1
def pathDegreeRoleTarget (a : Rat) := a/2880
def pathSourceRatio (c : Nat) := (primaryMax c+primaryMin c/2)/(primaryMin c/2)
def pathDegreeHostWidth (c : Nat) (a : Rat) :=
  natCeil (1000*(pathChart c a)^4/a+1600*pathSourceRatio c/a)+1

def pathSourceSlope (c : Nat) (a : Rat) :=
  let C := pathChart c a
  (24*(pathFreshScale c a:Rat)+48*C*C*(3*C+1))*Price.rowSlope C+14*C^4+2

def pathDegreeTickCost (c : Nat) (a : Rat) :=
  let C := pathChart c a
  let ρ := pathFloor c a
  let α := pathAmp c
  pathSourceSlope c a+C+BulkBoard.pathPaintSparseCap (ρ⁻¹*(ρ⁻¹*α)) ρ+
    ((3*pathDegreeWeight a*pathDegreeAmp c:Nat):Rat)+(3+2*C^2)+(3+6*α/ρ)

def pathDegreeTick (c : Nat) (a τ : Rat) :=
  min τ (quote (min (a/800) 1) (pathDegreeTickCost c a))

structure PathDegreeTicks (c : Nat) (a τ t : Rat) : Prop where
  pos : 0<t
  before : t≤τ
  role : 0<pathDegreeRoleTarget a
  weight : 80/a≤(pathDegreeWeight a:Rat)
  amp : pathAmp c≤(pathDegreeAmp c:Rat)
  host : ∀ w : Nat,pathDegreeHostWidth c a≤w →
    0<w ∧ 1600*pathSourceRatio c/a≤(w:Rat) ∧ 10*(pathChart c a)^4/(16*(w:Rat))≤a/800
  budget : ∀ u≤t,
    pathSourceSlope c a*u≤a/800 ∧
    pathChart c a*u≤a/800 ∧
    u*BulkBoard.pathPaintSparseCap ((pathFloor c a)⁻¹*((pathFloor c a)⁻¹*pathAmp c)) (pathFloor c a)≤a/80 ∧
    ((3*pathDegreeWeight a*pathDegreeAmp c:Nat):Rat)*u≤1 ∧
    ∀ δ≤u,∀ e≤u,
      3*δ+2*(pathChart c a)^2*e≤a/800 ∧
      ∀ r≤pathDegreeRoleTarget a,3*δ+(6*pathAmp c/pathFloor c a)*e+18*r≤a/80

set_option maxHeartbeats 2800000 in
theorem path_degree_ticks (c : Nat) {a τ : Rat} (c0 : 0<c) (a0 : 0<a) (τ0 : 0<τ) :
    PathDegreeTicks c a τ (pathDegreeTick c a τ) := by
  let C := pathChart c a
  let B := pathSourceSlope c a
  let ρ := pathFloor c a
  let α := pathAmp c
  let D := BulkBoard.pathPaintSparseCap (ρ⁻¹*(ρ⁻¹*α)) ρ
  let E := ((3*pathDegreeWeight a*pathDegreeAmp c:Nat):Rat)
  let K := 3+2*C^2
  let J := 3+6*α/ρ
  let Z := pathDegreeTickCost c a
  have ρ0 : 0<ρ := path_floor_pos c0 a0
  have iρ := Rat.le_of_lt (Rat.inv_pos.mpr ρ0)
  have α0 : 0≤α := Rat.le_trans (by decide) (amp c).1
  have C0 : 0≤C := Rat.add_nonneg (by decide) iρ
  have C2 := Rat.pow_nonneg (n:=2) C0
  have C4 := Rat.pow_nonneg (n:=4) C0
  have C5 := Rat.pow_nonneg (n:=5) C0
  have R0 : 0≤Price.rowSlope C := by unfold Price.rowSlope;grind only
  have pay0 : 0≤24*(pathFreshScale c a:Rat)+48*C*C*(3*C+1) :=
    Rat.add_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) C0) C0)
        (Rat.add_nonneg (Rat.mul_nonneg (by decide) C0) (by decide)))
  have B0 : 0≤B := by
    change 0≤_+14*C^4+2
    exact Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg pay0 R0) (Rat.mul_nonneg (by decide) C4)) (by decide)
  have D0 : 0≤D := Rat.add_nonneg
    (Rat.mul_nonneg (by decide) (Rat.mul_nonneg iρ (Rat.mul_nonneg iρ α0)))
    (Rat.mul_nonneg (by decide) iρ)
  have E0 : 0≤E := Rat.natCast_nonneg
  have K0 : 0≤K := by dsimp [K];grind only
  have j0 : 0≤6*α/ρ := Rat.mul_nonneg (Rat.mul_nonneg (by decide) α0) iρ
  have J0 : 0≤J := by dsimp [J];grind only
  have sum : Z=B+C+D+E+K+J := rfl
  have Z0 : 0≤Z := by grind only
  have ap : 0<a/800 := Rat.mul_pos a0 (Rat.inv_pos.mpr (by decide))
  obtain ⟨g0,gA,g1⟩ := narrow2 ap (by decide : (0:Rat)<1)
  have q := quote_spec g0 Z0
  obtain ⟨t0,tT,tQ⟩ := narrow2 τ0 q.1
  have ai := Rat.le_of_lt (Rat.inv_pos.mpr a0)
  have ca : 0≤80/a := Rat.mul_nonneg (by decide) ai
  have wth := (natCeil_between _ ca).1
  have ath := (natCeil_between _ α0).1
  refine ⟨t0,tT,Rat.mul_pos a0 (Rat.inv_pos.mpr (by decide)),?_,?_,?_,?_⟩
  · unfold pathDegreeWeight; rw [Rat.natCast_add,Rat.natCast_ofNat];grind only
  · unfold pathDegreeAmp; rw [Rat.natCast_add,Rat.natCast_ofNat];grind only
  · intro w ow
    have b0 := (primary_floor_ranges c0).2.2.2.2.1
    have m0 := (primary_floor_ranges c0).2.2.2.2.2.2
    have b2 : 0<primaryMin c/2 := Rat.mul_pos b0 (Rat.inv_pos.mpr (by decide))
    have r0 : 0≤pathSourceRatio c := Rat.mul_nonneg (Rat.add_nonneg (by grind only) (Rat.le_of_lt b2))
      (Rat.le_of_lt (Rat.inv_pos.mpr b2))
    have sb : 0≤1600*pathSourceRatio c/a :=
      Rat.mul_nonneg (Rat.mul_nonneg (by decide) r0) ai
    have cb : 0≤1000*C^4/a :=
      Rat.mul_nonneg (Rat.mul_nonneg (by decide) C4) ai
    have scale := (natCeil_between _ (Rat.add_nonneg cb sb)).1
    have w0 : 0<w := by unfold pathDegreeHostWidth at ow;omega
    have ww := Rat.natCast_le_natCast.mpr ow
    unfold pathDegreeHostWidth at ww
    rw [Rat.natCast_add,Rat.natCast_ofNat] at ww
    change ((natCeil (1000*C^4/a+1600*pathSourceRatio c/a):Nat):Rat)+1≤_ at ww
    have room : 1000*C^4/a≤(w:Rat) := by grind only
    refine ⟨w0,by grind only,?_⟩
    have ww0 := Rat.natCast_pos.mpr w0
    have pay := Rat.mul_le_mul_of_nonneg_right room (Rat.le_of_lt a0)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt a0)] at pay
    apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos (by decide : (0:Rat)<16) ww0)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos (by decide : (0:Rat)<16) ww0))]
    simp only [Rat.div_def]
    have h := Rat.mul_le_mul_of_nonneg_right pay (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<50)))
    grind only
  · intro u hu
    have use := q.2.2 u (Rat.le_trans hu tQ)
    have use (x : Rat) (x0 : 0≤x) (hx : x≤Z) : x*u≤min (a/800) 1 := by
      by_cases ur : 0≤u
      · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hx ur) (by rwa [Rat.mul_comm u Z] at use)
      · have un : u≤0 := by grind
        exact Rat.le_trans (by simpa only [Rat.mul_zero] using Rat.mul_le_mul_of_nonneg_left un x0) (Rat.le_of_lt g0)
    have b := Rat.le_trans (use B B0 (by grind only)) gA
    have c := Rat.le_trans (use C C0 (by grind only)) gA
    have d := Rat.le_trans (use D D0 (by grind only)) gA
    have e := Rat.le_trans (use E E0 (by grind only)) g1
    have k := Rat.le_trans (use K K0 (by grind only)) gA
    have jj := Rat.le_trans (use J J0 (by grind only)) gA
    refine ⟨b,c,by rw [Rat.mul_comm];simp only [Rat.div_def] at d ⊢;grind only,e,?_⟩
    intro x xu y yu
    have q := Rat.mul_le_mul_of_nonneg_left xu (by decide : (0:Rat)≤3)
    have t := Rat.mul_le_mul_of_nonneg_left yu (Rat.mul_nonneg (by decide : (0:Rat)≤2) C2)
    have yy := Rat.mul_le_mul_of_nonneg_left yu j0
    have h := rat_add_le q t
    have h' := rat_add_le q yy
    change 3*x+2*C^2*y≤a/800 ∧ _
    refine ⟨by dsimp [K] at k;grind only,?_⟩
    intro r rr
    have r' := Rat.mul_le_mul_of_nonneg_left rr (by decide : (0:Rat)≤18)
    dsimp [J] at jj
    unfold pathDegreeRoleTarget at r'
    change 3*x+(6*α/ρ)*y+18*r≤a/80
    simp only [Rat.div_def] at jj r' h' ⊢
    grind only
end BHPT.AtomPrep.Parity
