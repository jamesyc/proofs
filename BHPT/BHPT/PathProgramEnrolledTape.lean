module
public import BHPT.PathProgramPriorTupleRead
public import BHPT.PathProgramPriorVariance
public import BHPT.PathProgramWholeSample

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot
variable {g n c d h w K k l b : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c) (a0 : 0<a)
    (stock : hostBudget n≤162*c*bareStock F P)
    (cut : pathFillCutoff w K c≤hostOrder n) (fine : pathTiltSeed c≤h)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (prices : PathPrices U n a ζ G)
local notation "N" => (hostOrder n)
local notation "small" => (prepRadius A.Z)
local notation "α" => (pathAmp c)
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)
local notation "Wide" => (pathSamplerPrice w K c b N a)
local notation "Cat" => (A.priorCatalogue s c0 stock cut fine B T prices)
local notation "Writers" => (A.priorWriters s c0 stock cut fine)
local notation "Snapshot" => (A.priorSnapshot B T c0)

variable (l0 : 1≤l) (lv : 16≤Nat.log2 (hostOrder n))
    (v20 : 20≤hostOrder n) (rank : K+1≤hostOrder n) (enough : 3*K+16≤k)
    (other : List (BulkColumn (hostOrder n) g 5)) (mixed : List (P3Read (hostOrder n) g 5))
    (nb : other.length≤(hostOrder n)^(3*K+14)) (mb : mixed.length≤(hostOrder n)^(3*K+15))
    (eligible : ∀ y∈other,y.arity+1≤pathSamplerPrice w K c b (hostOrder n) a ∧
      y.Calibrated (pathSamplerPrice w K c b (hostOrder n) a) ∧ y.Far (rosterHome A.X.hub) (prepRadius A.Z))
    (mix : ∀ z∈mixed,z.FullBudgets (T.bulkPaint A.Z.steps B.scale) A.Z.reach)

local notation "Var" => (A.priorVarianceColumns s l0 c0 B T)

noncomputable def enroll_native : A.Enrollment (a:=a) (b:=b) B T :=
  A.enroll_prior s c0 a0 stock cut fine B T prices l0 lv v20 rank enough (Var++other) mixed
    (by
      rw [List.length_append,A.prior_variance_count]
      have e : N≤N^(3*K+14) := by
        simpa only [Nat.pow_one] using (Nat.pow_le_pow_right (show 0<N from Nat.succ_pos _)
          (show 1≤3*K+14 by omega))
      have q := Nat.add_le_add e nb
      rw [←Nat.mul_two] at q
      apply Nat.le_trans q
      rw [show 3*K+15=3*K+14+1 by omega,Nat.pow_succ]
      exact Nat.mul_le_mul_left _ (Nat.le_trans (by decide) v20)) mb
    (fun y m=>match List.mem_append.mp m with
      | .inl v=>A.prior_variance_eligible s l0 c0 B T a0 y v
      | .inr v=>eligible y v) mix

local notation "E" => (A.enroll_native s c0 a0 stock cut fine B T prices l0 lv v20 rank enough other mixed nb mb eligible mix)

set_option quotPrecheck false
theorem native_tape_reads {δ : Rat} (J₀ J₁ J₂ : List (Fin g)) (n₀ : J₀.Nodup) (n₁ : J₁.Nodup)
    (n₂ : J₂.Nodup) (J : List (Fin g)) (nJ : J.Nodup)
    (allow : Fin g→Fin N→Bool) (excluded : Fin N→Fin N→Bool) (rates : Fin g→Rat)
    (Q : A.WholeSample c0 B T E J₀ J₁ J₂ n₀ n₁ n₂ J nJ allow excluded rates δ) :
    (∀ y∈A.priorColumns s l0 lv c0 B T prices,y.Read Paint Q.m.d Q.m.k Q.m.ω Q.m.σ δ A.Z.loss) ∧
    (∀ y∈A.priorLinks c0 B T,y.Read Paint Q.m.d Q.m.k Q.m.ω Q.m.σ δ A.Z.loss) ∧
    (∀ y∈A.priorVarianceColumns s l0 c0 B T,y.Read Paint Q.m.d Q.m.k Q.m.ω Q.m.σ δ A.Z.loss) ∧
    (∀ y∈other,y.Read Paint Q.m.d Q.m.k Q.m.ω Q.m.σ δ A.Z.loss) ∧
    (Cat).Sample (BulkGauge.state Paint Q.m.d Q.m.k Q.m.ω) Q.m.σ δ A.Z.loss ∧
    (∀ z,(Snapshot).Heard (hubIncidence (rosterHome A.X.hub)) small z Writers K α δ A.Z.loss
      (BulkGauge.state Paint Q.m.d Q.m.k Q.m.ω) Q.m.σ) := by
  exact ⟨fun y m=>Q.columns y (List.mem_append_left _ (List.mem_append_left _ m)),
    fun y m=>Q.columns y (List.mem_append_left _ (List.mem_append_right _ m)),
    fun y m=>Q.columns y (List.mem_append_right _ (List.mem_append_left _ m)),
    fun y m=>Q.columns y (List.mem_append_right _ (List.mem_append_right _ m)),
    A.prior_tuple_reads s c0 stock cut fine B T prices _ _ δ A.Z.loss A.Z.loss_pos Q.tuples⟩

end BHPT.AtomPrep.Parity.PathOpening
