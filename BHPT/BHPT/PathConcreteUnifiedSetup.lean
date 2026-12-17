module
public import BHPT.PathProgramUnifiedSize
public import BHPT.PathConcreteUnifiedMesh
public import BHPT.PathConcreteUnifiedPost

@[expose] public section
namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments FrozenHubCopies
open AtomDecomposition Scaffold FamilyAnchorState NativeAnchorRun PathOpening Binary RawThin BulkSnapshot

variable {c h : Nat} {U : Orders c (pathSeed c) h} {goal : Rat}

def unifiedL (c : Nat) (a μ τ : Rat) : Nat :=
  max (thinFactor (τ/4) (windowFactor (pathAmp c) (pathFloor c a) μ) τ)
    (10*screenFactor (pathWidePrecision τ) (pathFreshScale c a) (priorVarianceCap c))

def unifiedW (c : Nat) (a μ τ : Rat) : Nat :=
  max (max (pathNativeWidth c (unifiedL c a μ τ) a) (pathPressureCut c a μ))
    (max (pathDegreeHostWidth c a) (slotStructuralTariff (pathAmp c) (pathFloor c a) μ (a/16)))

def unifiedK (c : Nat) (a μ τ : Rat) : Nat := minAtomSize (unifiedW c a μ τ) (pathDegreeL c a)+1

theorem concrete_unified_size (c : Nat) (a μ : Rat) {τ : Rat} (t0 : 0<τ) :
    PathUnifiedSize c a τ μ (pathWidePrecision τ) (unifiedL c a μ τ) (unifiedW c a μ τ)
      (pathDegreeL c a) (unifiedK c a μ τ) (3*unifiedK c a μ τ+16) := by
  let χ := pathWidePrecision τ
  let L := max (thinFactor (τ/4) (windowFactor (pathAmp c) (pathFloor c a) μ) τ)
    (10*screenFactor χ (pathFreshScale c a) (priorVarianceCap c))
  let w := max (max (pathNativeWidth c L a) (pathPressureCut c a μ))
    (max (pathDegreeHostWidth c a) (slotStructuralTariff (pathAmp c) (pathFloor c a) μ (a/16)))
  let l := pathDegreeL c a
  let K := minAtomSize w l+1
  have n : pathNativeWidth c L a≤w := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)
  have s : 1944*c+1≤w := Nat.le_trans (Nat.le_max_left ..) n
  obtain ⟨p,q⟩ := path_wide_precision t0
  exact ⟨p,q,Nat.le_max_left ..,Nat.le_max_right ..,n,
    Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..),
    Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..),
    Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..),Nat.le_of_lt s,
    Nat.le_refl _,Nat.succ_pos _,Nat.le_succ _,Nat.succ_pos _,Nat.le_refl _⟩

/-- The existing readiness proof with its exact pre-host arithmetic
witnesses exposed as data. There is no postselection of any tolerance. -/
def canonicalPathSetup (U : Orders c (pathSeed c) h) (c0 : 0<c) (g0 : 0<goal) :
    PathUnifiedSetup U goal :=
  let z := pathPaidTolerance U goal
  let a := pathEarlySlack U goal
  let σ := pressureSigma c a
  let u := unifiedPin c a
  let τ := unifiedTiny c a z
  let μ : Rat := 1/2
  let χ := pathWidePrecision τ
  let L := unifiedL c a μ τ
  let w := unifiedW c a μ τ
  let l := pathDegreeL c a
  let K := unifiedK c a μ τ
  let ζ := unifiedZodiac c K a μ τ
  let δ := unifiedPostTick c K a μ τ
  let p := path_unified_prices U g0
  let q := concrete_unified_mesh c0 p.apos p.zpos
  ⟨z,a,σ,u,τ,χ,L,w,l,K,3*K+16,ζ,δ,δ,δ,c0,p,q,
    concrete_unified_size c a μ q.pressure.tiny,
    concrete_unified_post c0 p.apos (by decide +kernel : (0:Rat)<1/2) Rat.le_refl q⟩

end BHPT.AtomPrep.Parity
