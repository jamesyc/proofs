module
public import BHPT.PathProgramUnifiedPrices
public import BHPT.PathProgramDegreeCutoff
public import BHPT.PathProgramStageBMesh
public import BHPT.PathProgramMasterWide

@[expose] public section

namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments FrozenHubCopies
open AtomDecomposition Scaffold FamilyAnchorState NativeAnchorRun PathOpening Binary RawThin BulkSnapshot

variable {c h : Nat} {U : Orders c (pathSeed c) h} {goal : Rat}

structure PathUnifiedSize (c : Nat) (a τ μ : Rat) (χ L w l K k : Nat) : Prop where
  chi : 5≤χ
  precision : 2617≤τ*(2:Rat)^χ
  thin : thinFactor (τ/4) (windowFactor (pathAmp c) (pathFloor c a) μ) τ≤L
  wide : 10*screenFactor χ (pathFreshScale c a) (priorVarianceCap c)≤L
  native : pathNativeWidth c L a≤w
  pressure : pathPressureCut c a μ≤w
  degree : pathDegreeHostWidth c a≤w
  slots : slotStructuralTariff (pathAmp c) (pathFloor c a) μ (a/16)≤w
  stock : 1944*c≤w
  height : pathDegreeL c a≤l
  lpos : 1≤l
  atoms : minAtomSize w l≤K
  kpos : 0<K
  samples : 3*K+16≤k

theorem path_unified_size (c : Nat) (a μ : Rat) {τ : Rat} (t0 : 0<τ) :
    ∃ χ L w l K k, PathUnifiedSize c a τ μ χ L w l K k := by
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
  exact ⟨χ,L,w,l,K,3*K+16,p,q,Nat.le_max_left ..,Nat.le_max_right ..,n,
    Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..),
    Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..),
    Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..),Nat.le_of_lt s,
    Nat.le_refl _,Nat.succ_pos _,Nat.le_succ _,Nat.succ_pos _,Nat.le_refl _⟩

structure PathUnifiedSetup (U : Orders c (pathSeed c) h) (goal : Rat) where
  z : Rat
  a : Rat
  σ : Rat
  u : Rat
  τ : Rat
  χ : Nat
  L : Nat
  w : Nat
  l : Nat
  K : Nat
  k : Nat
  ζ : Rat
  δ : Rat
  π : Rat
  εb : Rat
  base : 0<c
  prices : PathUnifiedPrices U goal z a
  pre : PathUnifiedMesh c a z σ u τ
  sizes : PathUnifiedSize c a τ (1/2) χ L w l K k
  post : PathUnifiedPost c K a (1/2) τ ζ δ π εb

theorem path_unified_setup (U : Orders c (pathSeed c) h) (c0 : 0<c) (g0 : 0<goal) :
    Nonempty (PathUnifiedSetup U goal) := by
  have p := path_unified_prices U g0
  obtain ⟨σ,u,τ,q⟩ := choose_path_unified_mesh c0 p.apos p.zpos
  obtain ⟨χ,L,w,l,K,k,s⟩ := path_unified_size c (pathEarlySlack U goal) (1/2) q.pressure.tiny
  obtain ⟨ζ,δ,π,εb,r⟩ := choose_path_unified_post (K:=K) c0 p.apos
    (by decide +kernel : (0:Rat)<1/2) Rat.le_refl q
  exact ⟨⟨_,_,σ,u,τ,χ,L,w,l,K,k,ζ,δ,π,εb,c0,p,q,s,r⟩⟩
end BHPT.AtomPrep.Parity
