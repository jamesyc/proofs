module
public import BHPT.PathProgramPinToll
public import BHPT.PhysicalLeafRatios

@[expose] public section

/-! A host-independent positive mesh pays both honest prior and tilted
pin budgets. No bound depends on the guest list, cutoff or the atom size. -/
namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary
variable {c : Nat} {a ζ π ε δ τ u t : Rat}

def quote (amount price : Rat) := amount/(1+price)

theorem quote_spec {x y : Rat} (p : 0<x) (q : 0≤y) :
    0<quote x y ∧ quote x y≤x ∧ ∀ z≤quote x y,z*y≤x := by
  have d : 0<1+y := by grind only
  have b : 0<quote x y := Rat.mul_pos p (Rat.inv_pos.mpr d)
  have r : quote x y*(1+y)=x := Rat.div_mul_cancel (Rat.ne_of_gt d)
  have u := Rat.mul_nonneg (Rat.le_of_lt b) q
  refine ⟨b,by grind only,fun z l=>?_⟩
  have m := Rat.mul_le_mul_of_nonneg_right l q
  grind only

local notation "ρ" => (pathFloor c a)
local notation "C" => (pathChart c a)
local notation "H" => (primaryMax c)
local notation "F" => (pathEnvelope c)
local notation "α" => (pathAmp c)
local notation "χ" => (3+8*H+(H+1/2))
local notation "inc" => (α^3*ρ⁻¹*F)
def pathMesh (c : Nat) (a u ε : Rat) :=
  let ρ₁ := pathFloor c a
  let H₁ := primaryMax c
  let α₁ := pathAmp c
  let C₁ := pathChart c a
  min
    (pinch4 (priorPrecision u C₁ ρ₁ H₁ (8*H₁)) (PinToll.precision α₁ ρ₁ (8*H₁) u)
      (quote (priorLinkRate u C₁) ρ₁⁻¹) (u/2000))
    (pinch4 (quote (u/4) (α₁^3*ρ₁⁻¹*pathEnvelope c)) (quote ε (3+8*H₁+(H₁+1/2))) (pathSigma c a) 1)

structure MeshSpec (c : Nat) (a u ε t : Rat) : Prop where
  pos : 0<t
  one : t≤1
  kappa : t≤pathSigma c a
  pins : ∀ δ≤t, ∀ ζ≤t, ∀ π≤t, PinTicks c a u δ ζ π
  prior : ∀ δ≤t, ∀ ζ≤t, ∀ π≤t, ∀ τ, 0<τ → τ≤t → PriorTicks c a u δ ζ π τ
  incoming : ∀ δ≤t, ∀ ζ≤t, ∀ e≤t, 0≤e → ∀ x≤8*primaryMax c,
    3*δ+x*e+ζ*(primaryMax c+1/2)≤ε

theorem path_mesh_spec (c0 : 0<c) (a0 : 0<a) (u0 : 0<u) (u1 : u≤1) (e0 : 0<ε) :
    MeshSpec c a u ε (pathMesh c a u ε) := by
  have m := original_ranges c0
  have r := path_floor_pos c0 a0
  have p := Rat.inv_pos.mpr r
  have y : 0≤C := Rat.add_nonneg (by decide) (Rat.le_of_lt p)
  have h := Rat.le_of_lt m.m0
  have b := Rat.mul_nonneg (by decide : (0:Rat)≤8) h
  have A := Rat.le_trans (by decide : (0:Rat)≤1) (PathOpening.amp c).1
  have f : 0≤F := Rat.add_nonneg h (Rat.mul_nonneg (Rat.le_of_lt m.b0)
    (Rat.le_of_lt (Rat.inv_pos.mpr (by decide))))
  have o := prior_precision_pos u C ρ H (8*H) u0 y r h b
  have pin := PinToll.precision_pos A r b u0
  have g := quote_spec o.1 (Rat.le_of_lt p)
  have j := quote_spec (Rat.mul_pos u0 (Rat.inv_pos.mpr (by decide : (0:Rat)<4)))
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.pow_nonneg (n:=3) A) (Rat.le_of_lt p)) f)
  have val : 0≤H+1/2 := by simp only [Rat.div_def];grind only
  have i := quote_spec e0 (Rat.add_nonneg (Rat.add_nonneg (by decide : (0:Rat)≤3) b) val)
  have left := narrow4 o.2 pin g.1 (Rat.mul_pos u0 (Rat.inv_pos.mpr (by decide : (0:Rat)<2000)))
  have right := narrow4 j.1 i.1 (path_sigma_bound c0 a0).1 (by decide : (0:Rat)<1)
  obtain ⟨l,ls,rs⟩ := narrow2 left.1 right.1
  let z := pathMesh c a u ε
  have d := Rat.le_trans ls left.2.1
  have e := Rat.le_trans ls left.2.2.1
  have t := Rat.le_trans ls left.2.2.2.1
  have x := Rat.le_trans ls left.2.2.2.2
  have q := Rat.le_trans rs right.2.1
  have w := Rat.le_trans rs right.2.2.1
  refine ⟨l,Rat.le_trans rs right.2.2.2.2,Rat.le_trans rs right.2.2.2.1,?_,?_,?_⟩
  · exact fun _ l _ m _ n=>⟨u0,u1,Rat.le_trans l e,Rat.le_trans n e,j.2.2 _ (Rat.le_trans m q)⟩
  · exact fun _ l _ m _ n _ b h=>⟨u0,u1,b,Rat.le_trans l d,Rat.le_trans m d,Rat.le_trans n d,
      Rat.le_trans h (Rat.le_trans t g.2.1),Rat.le_trans n x,g.2.2 _ (Rat.le_trans n t)⟩
  intro δ ld ζ lz e le e0 x sx
  have hd := Rat.mul_le_mul_of_nonneg_left ld (by decide : (0:Rat)≤3)
  have hz := Rat.mul_le_mul_of_nonneg_right lz val
  have he := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right sx e0)
    (Rat.mul_le_mul_of_nonneg_left le b)
  have final : z*χ≤ε := i.2.2 _ w
  exact Rat.le_trans (rat_add_le (rat_add_le hd he) hz) (by
    change 3*z+8*H*z+z*(H+1/2)≤ε
    grind only)

variable {g n d h w K k l : Nat} {F₀ : Family g} {P : (i : Fin g)→BarePacking (F₀ i)}
    {U : Orders c d h} {G : PColorScale}

theorem PathOpening.incoming_paid
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (c0 : 0<c) (prices : PathPrices U n a ζ G) (B : A.X.PathSourceBank A.J G)
    (spec : MeshSpec c a u ε t) (d₁ : δ≤t) (z₁ : ζ≤t) (p₁ : π≤t) :
    3*δ+B.bank.scale*H*A.Z.loss+ζ*(H+1/2)≤ε := by
  have m := (original_ranges c0).m0
  exact spec.incoming _ d₁ _ z₁ _ (Rat.le_trans A.frame.tape.loss p₁) A.Z.loss_pos _
    (by rw [B.scale];exact Rat.mul_le_mul_of_nonneg_right (prices.inflate c0) (Rat.le_of_lt m))

end BHPT.AtomPrep.Parity
