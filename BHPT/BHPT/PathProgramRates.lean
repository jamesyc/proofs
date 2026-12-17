module
public import BHPT.AtomStockChooseP
public import BHPT.PathProgramOpening
public import BHPT.PhysicalSourceTape

@[expose] public section
namespace BHPT.AtomPrep.Parity
open Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
variable {g n c d h k w K l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}

def pathSeed (c : Nat) := natCeil (4/primaryMin c)
def pathKappa (c : Nat) := prepKappa c/2
def pathSigma (c : Nat) (a : Rat) := min (a/10) (pathKappa c/1000)
def pathFloor (c : Nat) (a : Rat) := min (primaryMin c/2) (min (pathKappa c/20) (pathSigma c a))
def pathLower (U : Orders c d h) : Rat := ((4*(U.v*U.v):Nat):Rat)⁻¹
def pathRatio (U : Orders c d h) (n : Nat) := Volume.fraction (n:=n) (U.pathEdges n)
def pathBroad (U : Orders c d h) (n : Nat) := (U.broad n:Rat)/(hostOrder n:Rat)

theorem path_lower_positive (U : Orders c d h) : 0<pathLower U :=
  Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.mul_pos (by decide) (Nat.mul_pos U.positive.2.1 U.positive.2.1)))

private theorem protected_ratio {b v : Nat} (c0 : 0<c)
    (big : 16*pathSeed c*b<v) : (b:Rat)/(v:Rat)≤primaryMin c/64 := by
  have d := (primary_floor_ranges c0).2.2.2.2.1
  have t : 4/primaryMin c≤(pathSeed c:Rat) :=
    (natCeil_between _ (Rat.le_of_lt (Rat.mul_pos (by decide) (Rat.inv_pos.mpr d)))).1
  have h := Rat.mul_le_mul_of_nonneg_right t (Rat.le_of_lt d)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt d)] at h
  have m := Rat.mul_le_mul_of_nonneg_right h (Rat.natCast_nonneg (a:=b))
  have u := Rat.natCast_le_natCast.mpr (Nat.le_of_lt big)
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at u
  have p := Rat.mul_le_mul_of_nonneg_right u (Rat.le_of_lt d)
  have vp := Rat.natCast_pos.mpr (show 0<v by omega)
  apply Rat.le_of_mul_le_mul_right _ vp
  rw [Rat.div_mul_cancel (Rat.ne_of_gt vp)]
  simp only [Rat.div_def]
  grind only

theorem path_rates (U : Orders c (pathSeed c) h) (c0 : 0<c) (big : U.threshold≤n) :
    pathLower U≤pathRatio U n ∧ pathRatio U n≤primaryMin c/64 ∧
    0≤pathBroad U n ∧ pathBroad U n≤primaryMin c/64 := by
  have b := U.protection big
  have p := (U.positive_path big).2
  have n0 := Nat.lt_of_le_of_lt (Nat.zero_le _) b.2.2.1
  have den := Rat.natCast_pos.mpr n0
  have v0 : (0:Rat)<(hostOrder n:Rat) := Rat.natCast_pos.mpr (Nat.succ_pos _)
  refine ⟨?_,protected_ratio c0 (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) b.2.2.1),
    Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr v0)),protected_ratio c0 b.1⟩
  have lo := Rat.natCast_le_natCast.mpr p
  rw [Rat.natCast_mul (a:=4*(U.v*U.v))] at lo
  have den2 := Rat.natCast_pos.mpr (show 0<4*(U.v*U.v) from
    Nat.mul_pos (by decide) (Nat.mul_pos U.positive.2.1 U.positive.2.1))
  change ((4*(U.v*U.v):Nat):Rat)⁻¹≤(U.pathEdges n:Rat)/(hostBudget n:Rat)
  apply Rat.le_of_mul_le_mul_right _ den
  rw [Rat.div_mul_cancel (Rat.ne_of_gt den)]
  apply Rat.le_of_mul_le_mul_left _ den2
  rwa [←Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt den2),Rat.one_mul]


theorem path_sigma_bound (c0 : 0<c) {a : Rat} (p : 0<a) :
    0<pathSigma c a ∧ pathSigma c a≤a/10 ∧ pathSigma c a≤pathKappa c/1000 := by
  have d := (primary_floor_ranges c0).2.2.2.2.1
  unfold pathSigma pathKappa prepKappa
  rw [Rat.min_def]
  split <;> simp only [Rat.div_def] at * <;> grind only

theorem path_floor_pos (c0 : 0<c) {a : Rat} (p : 0<a) : 0<pathFloor c a := by
  have d := (primary_floor_ranges c0).2.2.2.2.1
  have z := (path_sigma_bound c0 p).1
  unfold pathFloor
  rw [Rat.min_def,Rat.min_def]
  unfold pathKappa prepKappa
  split <;> try split
  all_goals simp only [Rat.div_def] at * <;> grind only

structure PathPrices (U : Orders c d h) (n : Nat) (a ζ : Rat) (C : PColorScale) : Prop where
  path : C.path=pathRatio U n
  broad : C.broad=pathBroad U n
  slack : C.slack=a
  delta : C.δ=primaryMin c
  kappa : C.κ=pathKappa c
  sigma : C.σ=pathSigma c a
  zeta : C.ζ=ζ
  physical : 8*C.reserve≤primaryMin c/2
  slots : 8*C.broad≤primaryMin c/2
  margin : 8*C.ζ≤primaryMin c/2

theorem PathPrices.floor {U : Orders c d h} {a ζ : Rat} {C : PColorScale}
    (T : PathPrices U n a ζ C) : C.jointFloor=pathFloor c a := by
  rw [PColorScale.jointFloor,T.delta,T.kappa,T.sigma];rfl

theorem path_color_choice (U : Orders c (pathSeed c) h) (c0 : 0<c) (big : U.threshold≤n)
    {a ζ : Rat} (a0 : 0<a) (a1 : 2*a<pathLower U)
    (z0 : 0<ζ) (zs : ζ≤pathSigma c a) : ∃ C,PathPrices U n a ζ C := by
  obtain ⟨d,d1,_⟩ := (primary_floor_ranges c0).2.2.2.2
  obtain ⟨pp,px,b0,bx⟩ := path_rates U c0 big
  have sm := path_sigma_bound c0 a0
  have p : 2*a<pathRatio U n := by grind only
  have max : pathRatio U n≤primaryMin c/2 := by simp only [Rat.div_def] at px ⊢;grind only
  have k0 : 0<pathKappa c := by unfold pathKappa prepKappa;simp only [Rat.div_def];grind only
  have k1 : pathKappa c≤1 := by unfold pathKappa prepKappa;simp only [Rat.div_def];grind only
  have broad : pathBroad U n≤pathKappa c/4 := by
    unfold pathKappa prepKappa
    simp only [Rat.div_def] at bx ⊢
    grind only
  let z := ζ/pathSigma c a
  have zero : 0≤z := Rat.mul_nonneg (Rat.le_of_lt z0) (Rat.le_of_lt (Rat.inv_pos.mpr sm.1))
  have eq : pathSigma c a*z=ζ := by
    unfold z
    rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt sm.1)]
  have one : z≤1 := by
    apply Rat.le_of_mul_le_mul_left _ sm.1
    rwa [eq,Rat.mul_one]
  let C := PColorScale.choose _ _ _ _ _ z a0 p max d1 b0 broad k0 k1 zero one
  refine ⟨C,rfl,rfl,rfl,rfl,rfl,rfl,eq,?_,?_,?_⟩
  · change 8*(pathRatio U n-2*a)≤_
    simp only [Rat.div_def] at px ⊢;grind only
  · change 8*pathBroad U n≤_
    simp only [Rat.div_def] at bx ⊢;grind only
  · have m := Rat.le_trans zs sm.2.2
    change 8*(pathSigma c a*z)≤_
    rw [eq]
    unfold pathKappa prepKappa at m
    simp only [Rat.div_def] at m ⊢;grind only


theorem PathPrices.inflate {U : Orders c d h} {a ζ : Rat} {C : PColorScale}
    (T : PathPrices U n a ζ C) (c0 : 0<c) :
    inflationPair C.physicalKeep C.slotKeep C.ζ≤8 := by
  have d := (primary_floor_ranges c0).2.2.2.2.2.1
  have x := T.physical
  have y := T.slots
  have z := T.margin
  have h : (1:Rat)/2≤C.physicalKeep := by
    unfold PColorScale.reserve at x
    unfold PColorScale.physicalKeep
    simp only [Rat.div_def] at x ⊢
    grind only
  have i : (1:Rat)/2≤C.slotKeep := by
    unfold PColorScale.slotKeep
    simp only [Rat.div_def] at y ⊢
    grind only
  have p := C.keeps
  have q := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt p.2.2.1)
  have t := Rat.mul_le_mul_of_nonneg_left i (by decide +kernel : (0:Rat)≤1/2)
  have m := Rat.mul_pos p.1 p.2.2.1
  apply Rat.le_of_mul_le_mul_right _ m
  rw [inflationPair,Rat.div_mul_cancel (Rat.ne_of_gt m)]
  simp only [Rat.div_def] at z q t
  grind only

end BHPT.AtomPrep.Parity
