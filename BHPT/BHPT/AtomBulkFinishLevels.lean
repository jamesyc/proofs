module
public import BHPT.AtomBulkFinishRegister
public import BHPT.AtomSampleNaturalScale

@[expose] public section

/-! # A single explicit integer scale for public ordinary tests

The dyadic depth and local cut length, matrix degrees, geometric
degree, and sparse exceptions remain separate inputs. Only their
common log-log envelope is used for the following very coarse size
threshold. There is no dependence on the later placement, residual
labels, sampled marks or job count in this integer.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Binary Nibble

variable {v g c j K D b r n d C h : Nat} {α ρ ε : Rat} {P : BulkPaint v g c} {S : AtomTemplate v g}

/-- The width coefficient of a unary + binary mask with up to two
extra previous-direct-neighbor balls. -/
def bulkFenceTax (K : Nat) : Nat := K+2+(3+K)*4

def bulkAmplificationCost (K c C : Nat) (α ρ ε : Rat) : Nat :=
  1+C+(2*K+2)+(c+1)+bulkCatalogueBound K α ρ+
    bulkFenceMultiplier K (α^K) ε*bulkFenceTax K

def bulkTestCutoff (K c C h : Nat) (α ρ ε : Rat) : Nat :=
  let L := bulkAmplificationCost K c C α ρ ε
  max 16 (commonAmplificationCutoff (30*L^3) (h*3))

/-- These hypotheses are supplied from the geometric skeleton bounds;
by design they impose no estimate on a power of the whole read graph. -/
structure BulkSizes (v C h D b r n d : Nat) : Prop where
  degree : D+1≤2^(C*(v.log2.log2+1)^h)
  palette : b≤2^(C*(v.log2.log2+1)^h)+2*(D+1)^r
  radius : r≤C*(v.log2.log2+1)^h
  depth : n≤C*(v.log2.log2+1)^h
  localCut : d+1≤C*(v.log2.log2+1)^h

private theorem bulk_fence_tax_fits (K z D b r : Nat)
    (pos : 0<z) (degree : D+1≤2^z) (radius : r≤z)
    (palette : b≤2^z+2*(D+1)^r) :
    K+2+(3*((D+1)^r+b)+K*((D+1)^r+b)) ≤ bulkFenceTax K*2^(z^2) := by
  have le : z≤z^2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ pos
  have p := Nat.pow_le_pow_right (by decide : 0<2) le
  have q : (D+1)^r ≤ 2^(z^2) := by
    rw [Nat.pow_two z,Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left degree _) (Nat.pow_le_pow_right
      (Nat.pow_pos (by decide)) radius)
  have w : (D+1)^r+b ≤ 4*2^(z^2) := by omega
  have s := Nat.mul_le_mul_left (3+K) w
  have t := Nat.le_mul_of_pos_right (K+2) (Nat.pow_pos (a:=2) (n:=z^2) (by decide))
  rw [bulkFenceTax,Nat.add_mul _ ((3+K)*4),Nat.mul_assoc (3+K) 4,
    ←Nat.add_mul 3 K]
  exact Nat.add_le_add t s

theorem bulk_test_size (N : bulkTestCutoff K c C h α ρ ε≤v)
    (a : BulkSizes v C h D b r n d) :
    16≤v ∧
    bulkReadAmplifier (2*K+1) c D n d * bulkCatalogueBound K α ρ≤sampleScale v ∧
    bulkFenceMultiplier K (α^K) ε*(K+2+(3*((D+1)^r+b)+K*((D+1)^r+b)))≤v := by
  let L := bulkAmplificationCost K c C α ρ ε
  let u := v.log2.log2+1
  let z := L*u^h
  have L0 : 0<L := by unfold L bulkAmplificationCost;omega
  have bound : L≤z := Nat.le_mul_of_pos_right _ (Nat.pow_pos (show 0<u by unfold u; omega))
  have z0 := Nat.lt_of_lt_of_le L0 bound
  have widen : C*(v.log2.log2+1)^h≤z := Nat.mul_le_mul_right _
    (by unfold L bulkAmplificationCost;omega)
  have pow (x : Nat) (w : x≤L) : x≤2^z :=
    Nat.le_trans (Nat.le_trans w bound) (Nat.le_of_lt Nat.lt_two_pow_self)
  have p := Nat.pow_le_pow_right (by decide : 0<2) widen
  have deg := Nat.le_trans a.degree p
  have fee := bulk_fence_tax_fits K z D b r z0 deg (Nat.le_trans a.radius widen)
    (Nat.le_trans a.palette (Nat.add_le_add_right p _))
  have rx := bulk_read_amplifier_log (2*K+1) c D n d (bulkCatalogueBound K α ρ) z z0
    (pow _ (by unfold L bulkAmplificationCost; omega))
    (pow _ (by unfold L bulkAmplificationCost; omega))
    deg (Nat.le_trans a.depth widen) (Nat.le_trans a.localCut widen)
    (pow _ (by unfold L bulkAmplificationCost; omega))
  have start : 16≤v := Nat.le_trans (Nat.le_max_left ..) N
  have ample : 2^(30*z^3)≤sampleScale v := by
    have ex : 30*z^3=30*L^3*u^(h*3) := by
      unfold z
      rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_assoc]
    rw [ex]
    exact common_amplification_from_cutoff (30*L^3) (h*3) v (Nat.le_trans (Nat.le_max_right ..) N)
  refine ⟨start,Nat.le_trans rx ample,?_⟩
  let t := bulkFenceMultiplier K (α^K) ε
  have f : t*bulkFenceTax K≤2^z := pow _ (by unfold t L bulkAmplificationCost; omega)
  have i : z+z^2≤30*z^3 := by
    have n₀ : z≤z^3 := by
      simpa only [Nat.pow_one] using (Nat.pow_le_pow_right z0 (show 1≤3 by decide))
    have n₁ := Nat.pow_le_pow_right z0 (show 2≤3 by decide)
    omega
  have small := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) i) ample
  rw [Nat.pow_add] at small
  have w := Nat.le_trans (Nat.le_mul_of_pos_right (sampleScale v) (sample_scale_pos v))
    (by rw [←Nat.pow_two];exact Nat.pow_le_pow_right (sample_scale_pos v) (by decide : 2≤4))
  have s := Nat.le_trans w (sample_scale_fourth v (by omega))
  have j := Nat.mul_le_mul_left t fee
  rw [←Nat.mul_assoc] at j
  exact Nat.le_trans j (Nat.le_trans (Nat.mul_le_mul_right _ f) (Nat.le_trans small s))

namespace PublicBulk
variable (A : PublicBulk P K D b r α ρ)

/-- Unpacked credit and mask bounds for *every* full or pinned
forecast, valid at the named cutoff. -/
theorem budget (N : bulkTestCutoff K c C h α ρ ε≤v)
    (a : BulkSizes v C h D b r n d) :
    (bulkFenceMultiplier K (α^K) ε*(K+2+(3*((D+1)^r+b)+K*((D+1)^r+b)))≤v) ∧
    ∀ T∈catalogueOf A.jobs,
    let M := (bulkCatalogueBound K α ρ:Rat)
    TupleCreditFits (sampleScale v) (T.widthCap D M,T.totalCap D M) ∧
      TupleCreditFits (sampleScale v) T.colorCredit ∧
      TupleCreditFits (sampleScale v) (T.mergeCredit n d D) := by
  obtain ⟨m,read,room⟩ := bulk_test_size N a
  exact ⟨room,fun _ t => catalogue_coin_costs A.jobs (by omega) A.calibration
    A.positive A.probability D n d read t⟩

theorem feasible (N : bulkTestCutoff K c C h α ρ ε≤v) (a : BulkSizes v C h D b r n d)
    (J : BulkMenu S P) (m : J.item∈A.jobs)
    (H : BulkPattern v) (size : H.length=S.free) :
    (∃ W : BulkSlice J,W.shape=H) ↔
      (((A.sparse J.item).ground A.roster r).exclusions S).pass (BulkPattern.pins H)=true := by
  obtain ⟨cal,two⟩ := bounds m
  obtain ⟨one,width⟩ := (A.sparse J.item).width A.roster r A.cap (A.thin _ m) two
  let W := ((A.sparse J.item).ground A.roster r).exclusions S
  apply (mask_live m).possible _ H size
  intro X s
  have le := W.width one width (Nat.lt_of_lt_of_le s cal.rank)
  have q := (bulk_test_size N a).2.2
  have p := Nat.le_mul_of_pos_left
    (K+2+(3*((D+1)^r+b)+K*((D+1)^r+b)))
    (show 0<bulkFenceMultiplier K (α^K) ε by unfold bulkFenceMultiplier;omega)
  have i := Nat.le_trans p q
  change (W.extra X).length<v
  omega

end PublicBulk
end BHPT.AtomPrep.PinMerge
