module
public import BHPT.PathProgramPriorTuples
public import BHPT.AtomBulkFinishHeard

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
local notation "r" => A.X.bound.radius
local notation "small" => (prepRadius A.Z)
local notation "α" => (pathAmp c)
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)
local notation "f" => (PColorTargets.anchorFloor G)
local notation "chart" => (2+f⁻¹)
local notation "Wide" => (pathSamplerPrice w K c b N a)
local notation "Cat" => (A.priorCatalogue s c0 stock cut fine B T prices)
local notation "Writers" => (A.priorWriters s c0 stock cut fine)
local notation "Snapshot" => (A.priorSnapshot B T c0)
local notation "Tuples" => (A.priorTuples s c0 stock cut fine B T prices)

private theorem power_mono {x y : Rat} (x0 : 0≤x) (le : x≤y) (j : Nat) : x^j≤y^j := by
  induction j with
  | zero => rw [Rat.pow_zero,Rat.pow_zero]; exact Rat.le_refl
  | succ j ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih x0)
      (Rat.mul_le_mul_of_nonneg_left le (Rat.pow_nonneg (Rat.le_trans x0 le)))

include a0 in
theorem prior_tuples_eligible (t : AtomTupleForecast N g 5) (mem : t∈Tuples) :
    t.tags.length+1≤Wide ∧ ((N^t.free:Nat):Rat)*t.range≤(Wide:Rat) ∧
    (∀ L∈labelTuples N t.free,t.legal L=true→(t.tagsAt L).Pairwise fun x y=>
      ¬PairWithin (hubIncidence (rosterHome A.X.hub)) small
        (atomPair (literalPort x.1)) (atomPair (literalPort y.1))) := by
  have w := (A.sampler_width c0 a0 b).1
  have le := path_prior_floor_le prices
  have lp := path_floor_pos c0 a0
  have fp : 0<f := PColorTargets.anchor_floor_pos
  have invb : f⁻¹≤(pathFloor c a)⁻¹ := by
    apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos lp fp)
    have j := Rat.inv_mul_cancel f (Rat.ne_of_gt fp)
    have i := Rat.inv_mul_cancel (pathFloor c a) (Rat.ne_of_gt lp)
    grind only
  have chartb : chart≤pathChart c a := by unfold pathChart TipBook.Tape.chartRate;grind only
  have chart0 : 0≤chart := Rat.add_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr fp))
  have amp0 : 0≤α := Rat.le_trans (by decide) (amp c).1
  have first := Rat.mul_le_mul_of_nonneg_right (power_mono chart0 chartb 5)
    (Rat.mul_nonneg (Rat.pow_nonneg (n:=3) amp0) chart0)
  have comp := Rat.le_trans first (Rat.mul_le_mul_of_nonneg_left
    (Rat.mul_le_mul_of_nonneg_left chartb (Rat.pow_nonneg (n:=3) amp0))
    (Rat.pow_nonneg (n:=5) (Rat.le_trans chart0 chartb)))
  have board : bulkCatalogueBound K α G.jointFloor≤Wide := by
    rw [prices.floor]
    exact w.board
  have smallr : small≤r := by rw [A.frame.radius];omega
  have work := (Cat).path_tuple_split_valid (Snapshot).rate Writers (amp c).1 small Wide (max (2*K+1) 4)
    (Nat.le_max_left ..) (Nat.le_max_right ..) smallr board (Rat.le_trans comp w.spoke) t mem
  refine ⟨?_,work.2⟩
  have z : max (2*K+1) 4+1≤Wide := by
    have k := w.atoms
    have x := w.low
    rcases Nat.le_total (2*K+1) 4 with q|q
    · rw [Nat.max_eq_right q];omega
    · rw [Nat.max_eq_left q];omega
  exact Nat.le_trans (Nat.add_le_add_right work.1 1) z

variable (l0 : 1≤l) (lv : 16≤Nat.log2 (hostOrder n))
local notation "Prior" => (A.priorColumns s l0 lv c0 B T prices)
local notation "Links" => (A.priorLinks c0 B T)

private theorem prior_bill_length {v h O M T t k : Nat} (v20 : 20≤v) (t15 : 15≤t) (enough : t+1≤k)
    (hubs : h≤v^3) (orders : O≤6*v+v*h+v^t) (mixed : M≤v^t) (tuple : T≤v^t) :
    T+h+(O+M)≤v^k := by
  let top := v^t
  have v0 : 0<v := by omega
  have v2 : 2≤v := by omega
  have p : v≤top := by simpa only [top,Nat.pow_one] using (Nat.pow_le_pow_right v0 (show 1≤t by omega))
  have h3 : v^3≤top := Nat.pow_le_pow_right v0 (by omega)
  have h4 : v^4≤top := Nat.pow_le_pow_right v0 (by omega)
  have hV : v*h≤v^4 := by rw [show 4=1+3 from rfl,Nat.pow_add,Nat.pow_one];exact Nat.mul_le_mul_left v hubs
  have sumRoom : T+h+(O+M)≤11*top := by omega
  exact Nat.le_trans sumRoom (by
    apply Nat.le_trans (Nat.mul_le_mul_right top (show 11≤v by omega))
    rw [show v*top=v^(t+1) by simp [top,Nat.pow_succ']]
    exact Nat.pow_le_pow_right v0 enough)

include lv in
theorem prior_enrollment_count (v20 : 20≤N) (rank : K+1≤N) (enough : 3*K+16≤k)
    (other : List (BulkColumn N g 5)) (mixed : List (P3Read N g 5))
    (nb : other.length≤N^(3*K+15)) (mb : mixed.length≤N^(3*K+15)) :
    (Tuples).length+A.X.hub.length+((Prior++Links++other).length+mixed.length)≤N^k := by
  have p := A.prior_columns_count s l0 lv c0 B T prices
  have linkLen : (Links).length=N := by simp [priorLinks,Program.pathLinkColumns]
  have k₁ : 15≤3*K+15 := Nat.le_add_left ..
  have k₂ : (3*K+15)+1≤k := enough
  have h := A.prior_hubs_count s (Nat.le_trans (show 2≤20 by decide) v20)
  have u := A.prior_tuple_count s c0 stock cut fine B T prices l0 (Nat.le_trans (show 5≤20 by decide) v20) rank
  have bound : (Prior++Links++other).length≤6*N+N*A.X.hub.length+N^(3*K+15) := by
    rw [List.length_append,List.length_append,linkLen]
    apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right p N) nb)
    have c : 5*N+N*A.X.hub.length+N=6*N+N*A.X.hub.length := by
      rw [show 6=5+1 from rfl,Nat.add_mul,Nat.one_mul]
      ac_rfl
    rw [c]; exact Nat.le_refl _
  exact prior_bill_length v20 k₁ k₂ h bound mb u

set_option maxHeartbeats 1200000 in
noncomputable def enroll_prior
    (v20 : 20≤N) (rank : K+1≤N) (enough : 3*K+16≤k)
    (other : List (BulkColumn N g 5)) (mixed : List (P3Read N g 5))
    (nb : other.length≤N^(3*K+15)) (mb : mixed.length≤N^(3*K+15))
    (eligible : ∀ y∈other,y.arity+1≤Wide ∧ y.Calibrated Wide ∧ y.Far (rosterHome A.X.hub) small)
    (mix : ∀ z∈mixed,z.FullBudgets Paint A.Z.reach) :
    A.Enrollment (a:=a) (b:=b) B T where
  tuple := Tuples
  ordinary := Prior++Links++other
  mixed := mixed
  count := A.prior_enrollment_count s c0 stock cut fine B T prices l0 lv v20 rank enough other mixed nb mb
  tuples := A.prior_tuples_eligible s c0 a0 stock cut fine B T prices
  orders y mem := by
    rcases List.mem_append.mp mem with m|m
    · rcases List.mem_append.mp m with p|q
      · obtain ⟨cal,far,width⟩ := A.prior_columns_eligible s l0 lv c0 B T prices a0 y p
        exact ⟨width,cal,far⟩
      · obtain ⟨cal,far,width⟩ := (A.prior_links_eligible s c0 B T a0 (b:=b)).2 y q
        exact ⟨width,cal,far⟩
    · exact eligible y m
  mixedRows := mix

end BHPT.AtomPrep.Parity.PathOpening
