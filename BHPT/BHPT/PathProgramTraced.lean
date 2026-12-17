module
public import BHPT.PathProgramDegreeColumns
public import BHPT.PathProgramEnrolledTape

@[expose] public section

/-! One P draw. The ordinary sampler, posterior covariance tests,
endpoint observer groups and future B-D raw guards all read one kept
mask, merge table and colour assignment. -/
namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot
variable {g n c d h w K k l b : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π δ : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c) (a0 : 0<a)
    (stock : hostBudget n≤162*c*bareStock F P)
    (cut : pathFillCutoff w K c≤hostOrder n) (fine : pathTiltSeed c≤h)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (prices : PathPrices U n a ζ G) (l0 : 1≤l) (lv : 16≤Nat.log2 (hostOrder n))
    (extra : List (BulkColumn (hostOrder n) g 5))
    (allow : Fin g→Fin (hostOrder n)→Bool) (excluded : Fin (hostOrder n)→Fin (hostOrder n)→Bool)
    (rates : Fin g→Rat)
local notation "N" => (hostOrder n)
local notation "Wide" => (pathSamplerPrice w K c b (hostOrder n) a)
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)
local notation "Menu" => (A.degreeColumns s c0 stock cut fine B T l0)
local notation "O" => (A.offer c0 B T)
local notation "Raw" => (fullRawMenu (v:=N) A.rows.first A.rows.second A.rows.third A.firstUnique
  A.secondUnique A.thirdUnique A.rows.rows A.rows.distinct)
local notation "Cat" => (A.priorCatalogue s c0 stock cut fine B T prices)
local notation "Sk" => (A.S.rawSkeletonRoster A.X allow)

structure Traced (δ : Rat) where
  m : BulkSelection O
  outer : P3Outer Sk excluded Raw Paint (A.markMenu B T) δ G.reserve G.broad rates m.k
  depth : m.d=A.Z.reach
  margin : m.ζ=G.ζ
  old : m.old=A.X.skeletonEdges
  occupied : m.sk=A.X.occupied
  exceptional : m.Z=A.J.pin.exceptional
  radius : m.radius=A.X.bound.radius
  source : ∀ y∈A.priorColumns s l0 lv c0 B T prices,y.Read Paint m.d m.k m.ω m.σ δ A.Z.loss
  links : ∀ y∈A.priorLinks c0 B T,y.Read Paint m.d m.k m.ω m.σ δ A.Z.loss
  variance : ∀ y∈A.priorVarianceColumns s l0 c0 B T,y.Read Paint m.d m.k m.ω m.σ δ A.Z.loss
  degree : ∀ y∈Menu,y.Read Paint m.d m.k m.ω m.σ δ A.Z.loss
  columns : ∀ y∈extra,y.Read Paint m.d m.k m.ω m.σ δ A.Z.loss
  sample : (Cat).Sample (BulkGauge.state Paint m.d m.k m.ω) m.σ δ A.Z.loss
  heard : ∀ z,(A.priorSnapshot B T c0).Heard (hubIncidence (rosterHome A.X.hub)) (prepRadius A.Z)
    z (A.priorWriters s c0 stock cut fine) K (pathAmp c) δ A.Z.loss (BulkGauge.state Paint m.d m.k m.ω) m.σ
  mixed : ∀ t∈A.markMenu B T,Box (scoreOf (outer.extraLate m.d m.ω t) m.σ-
    expectation (probability G.reserve G.broad rates) (coordinates N g) (scoreOf (t.early Paint)))
    (3*δ+A.Z.loss*((List.finRange t.column.count).map fun i=>
      if paidMarks t.markers outer.tape i then (t.column.coeff i).abs else 0).sum)

set_option maxHeartbeats 1600000 in
include a0 in
theorem trace_draw
    (v20 : 20≤N) (rank : K+1≤N) (enough : 3*K+16≤k)
    (big : pathSamplerCutoff w K c b k a δ≤N) (full : hookCutoff (8*k+1) 9 4 δ≤N)
    (z : 0<ζ) (δ0 : 0<δ) (δs : δ≤ζ/8) (ps : π≤ζ/8)
    (amount : ∀ i,0≤rates i ∧ rates i≤G.broad)
    (room : extra.length≤N^(3*K+13))
    (eligible : ∀ y∈extra,y.arity+1≤Wide ∧ y.Calibrated Wide ∧
      y.Far (rosterHome A.X.hub) (prepRadius A.Z)) :
    Nonempty (A.Traced s c0 stock cut fine B T prices l0 lv extra allow excluded rates δ) := by
  have v16 : 16≤N := by omega
  have count : (Menu++extra).length≤N^(3*K+14) := by
    rw [List.length_append,A.degree_count]
    have old : N≤N^(3*K+13) := by simpa only [Nat.pow_one] using
      (Nat.pow_le_pow_right (show 0<N from Nat.succ_pos _) (show 1≤3*K+13 by omega))
    have q := Nat.add_le_add old room
    rw [←Nat.mul_two] at q
    apply Nat.le_trans q
    rw [show 3*K+14=3*K+13+1 by omega,Nat.pow_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have budget (y) (m : y∈Menu++extra) : y.arity+1≤Wide ∧ y.Calibrated Wide ∧
      y.Far (rosterHome A.X.hub) (prepRadius A.Z) := by
    rcases List.mem_append.mp m with hk|hk
    · exact A.degree_eligible s c0 stock cut fine B T l0 a0 prices b y hk
    exact eligible y hk
  have len := A.mark_menu_size B T v16 s.upper
  have cost := A.mark_menu_ready B T c0 a0 prices big s.upper
  let L := A.enroll_native s c0 a0 stock cut fine B T prices l0 lv v20 rank enough
    (Menu++extra) (A.markMenu B T) count len budget cost
  obtain ⟨Q⟩ := A.sample_whole c0 a0 prices big B T L A.rows.first A.rows.second A.rows.third
    A.firstUnique A.secondUnique A.thirdUnique A.rows.rows A.rows.distinct allow excluded rates s
    (by omega) full z δ0 δs ps amount
  obtain ⟨p,u,c,all,loaded,heard⟩ := A.native_tape_reads s c0 a0 stock cut fine B T prices
    l0 lv v20 rank enough (Menu++extra) (A.markMenu B T) count len budget cost _ _ _ _ _ _ _ _
    allow excluded rates Q
  exact ⟨⟨Q.m,Q.outer,Q.depth,Q.margin,Q.old,Q.occupied,Q.exceptional,Q.radius,p,u,c,
    fun y m=>all y (List.mem_append_left _ m),fun y m=>all y (List.mem_append_right _ m),
    loaded,heard,Q.mixed⟩⟩
end BHPT.AtomPrep.Parity.PathOpening
