module
public import BHPT.PathProgramPalette
public import BHPT.PhysicalJointCalibration
public import BHPT.PhysicalSnapshot
public import BHPT.PathCaseAPreRawMenu

@[expose] public section

/-! One predeclared polynomial and a common dyadic ceiling for all raw
queries, three-layer tuple/column reads, and guarded hub winners. -/
namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin
variable {g n c d h v w K k l b : Nat}

def pathAmp (c : Nat) := max 1 (EdgeLaw.Envelope.amp (prepKappa c) (primaryMax c+primaryMin c/2))
def pathChart (c : Nat) (a : Rat) := TipBook.Tape.chartRate (pathFloor c a)
def pathSamplerCost (c : Nat) := natCeil (3+2*(8*primaryMax c))
def pathSamplerCoeff (w K c b : Nat) (a : Rat) :=
  3*scaleIndex K (pathSamplerCost c) b (prepCoeff w K)
    (pathAmp c) (pathFloor c a) (pathChart c a) (primaryMax c+primaryMin c/2)
def pathSamplerPrice (w K c b v : Nat) (a : Rat) :=
  2^(pathSamplerCoeff w K c b a*(v.log2.log2+1)^10)
def pathSamplerCutoff (w K c b k : Nat) (a δ : Rat) :=
  max (bulkCylinderSampleCutoff k (pathSamplerCoeff w K c b a) 10 δ)
    (max (hookCutoff (8*k+1) 3 4 δ)
      (max (sampleScaleCutoff 4) (commonAmplificationCutoff (prepCoeff w K) 10)))

theorem path_sampler_size {v0 x : Nat} (p : 4≤v0) (q : x≤v0) : 2*(x+1)≤v0^2 := by
  have u := Nat.mul_le_mul_left v0 p
  rw [Nat.pow_two]
  omega

namespace PathOpening
variable {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π δ : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (c0 : 0<c) (a0 : 0<a)
    (prices : PathPrices U n a ζ G)
    (big : pathSamplerCutoff w K c b k a δ≤hostOrder n)
local notation "N" => hostOrder n
local notation "D₀" => (2*hubQuota w K (hostOrder n))
local notation "Wide" => (pathSamplerPrice w K c b (hostOrder n) a)
local notation "Coeff" => (pathSamplerCoeff w K c b a)

include c0 a0 in
theorem sampler_width (b : Nat) :
    JointWidth K (pathSamplerCost c) b D₀ D₀ A.X.gateWidth
      (pathSamplerPrice w K c b N a) (pathAmp c) (pathFloor c a)
      (pathChart c a) (primaryMax c+primaryMin c/2) (pathAmp c) (8*primaryMax c) ∧
    2≤pathSamplerCoeff w K c b a ∧ prepCoeff w K≤pathSamplerCoeff w K c b a := by
  have gate : A.X.gateWidth≤skeletonPerGuest N w K+A.X.columnCap+3 :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.le_of_eq A.frame.perGuest) (Nat.le_add_left ..)) _
  have quota : D₀≤skeletonPerGuest N w K := by unfold skeletonPerGuest; omega
  obtain ⟨base,deg,q,cost,cm,hc,pow⟩ :=
    public_width (c:=pathSamplerCost c) (marked:=b) (α:=pathAmp c)
      (ρ:=pathFloor c a) (C:=pathChart c a) (F:=primaryMax c+primaryMin c/2)
      (H:=prepCoeff w K) (j:=10) A.frame.guard quota gate
  have m := (primary_floor_ranges c0).2.2.2.2.2.2
  have f := (natCeil_between (3+2*(8*primaryMax c)) (by grind only)).1
  have e : 0≤pathAmp c := Rat.le_trans (by decide : (0:Rat)≤1) (by rw [pathAmp,Rat.max_def]; split <;> grind only)
  have j := joint_width base deg q cost e Rat.le_refl (path_floor_pos c0 a0) f
  rw [pow] at j
  exact ⟨j,cm,hc⟩

include c0 a0 big in
theorem sampler_rails :
    PathColorRails N Coeff 10 D₀ A.Z.steps A.Z.reach Wide 5 ∧
    2*(A.X.columnCap+1)≤(sampleScale N)^2 ∧
    matchingSizeCut (8*k) δ 1≤sampleScale N ∧
    hookCutoff (8*k+1) 3 4 δ≤N ∧ 16≤N := by
  obtain ⟨scale,hook,scale4,amplitude⟩ := Nat.max_le.mp big |>.imp_right fun t =>
    (Nat.max_le.mp t).imp_right Nat.max_le.mp
  obtain ⟨v16,t⟩ := Nat.max_le.mp scale
  obtain ⟨cut,large⟩ := Nat.max_le.mp t
  obtain ⟨W,y,r⟩ := A.sampler_width c0 a0 b
  have read := common_amplification_from_cutoff _ _ _ amplitude
  have size := path_sampler_size (sample_scale_from_cutoff _ _ scale4) (Nat.le_trans A.frame.guard.column read)
  have lim := Nat.le_trans A.frame.guard.rad (Nat.mul_le_mul_right _ r)
  rw [A.frame.radius] at lim
  have a₁ := Nat.le_mul_of_pos_left (A.Z.reach+1) A.Z.steps_pos
  have a₂ := Nat.le_mul_of_pos_right A.Z.steps (by omega : 0<A.Z.reach+1)
  unfold prepRadius mergeLogDepth at lim
  have q := W.low
  have l := W.quota
  exact ⟨⟨Nat.succ_pos _,by omega,by omega,large,q,l,by omega,by omega,Nat.le_refl _⟩,
    size,sample_scale_from_cutoff _ _ cut,hook,v16⟩


include c0 a0 prices in
theorem sampler_hub (b : Nat) (B : A.X.PathSourceBank A.J G) :
    B.bank.scale*primaryMax c≤((pathSamplerPrice w K c b N a):Rat) := by
  have u := (primary_floor_ranges c0).2.2.2.2.2.2
  rw [B.scale]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (prices.inflate c0) (by grind only))
    (A.sampler_width c0 a0 b).1.norm

theorem amp (c : Nat) : 1≤pathAmp c ∧
    EdgeLaw.Envelope.amp (prepKappa c) (primaryMax c+primaryMin c/2)≤pathAmp c := by
  rw [pathAmp,Rat.max_def];split <;> grind only

theorem rate (cut : pathFillCutoff w K c≤N) (s : NormalStock n F)
    (stock : hostBudget n≤162*c*bareStock F P) (fine : pathTiltSeed c≤h) :
    ((N:Nat):Rat)*(A.working c0 cut s stock fine).p≤pathAmp c := by
  change ((N:Nat):Rat)*EdgeLaw.Envelope.rate N (prepKappa c) (primaryMax c+primaryMin c/2)≤pathAmp c
  rw [EdgeLaw.Envelope.exact_amp (show 0<N from Nat.succ_pos _)]
  exact (amp c).2

end PathOpening
end BHPT.AtomPrep.Parity
