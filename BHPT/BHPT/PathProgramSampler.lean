module
public import BHPT.PathProgramSamplerScale

@[expose] public section

/-! A single P tape for the forced bare-path crop.  Raw inventory,
plain/marked tuple forecasts, old-anchor prices, and mixed slot/host
rows are all specified before its keep bits are chosen. -/
namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin
variable {g n c d h w K k l b : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π δ : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (c0 : 0<c) (a0 : 0<a)
    (prices : PathPrices U n a ζ G)
    (big : pathSamplerCutoff w K c b k a δ≤hostOrder n)
local notation "N" => hostOrder n
local notation "D₀" => (2*hubQuota w K (hostOrder n))
local notation "Wide" => (pathSamplerPrice w K c b (hostOrder n) a)
local notation "Coeff" => (pathSamplerCoeff w K c b a)

theorem incidence (x) : (rosterIncidence A.X.hub x).length≤D₀ := by
  rw [←A.frame.degree];exact A.X.bound.fixedRoom _

include A prices in
theorem broad : 0<G.broad ∧ G.broad≤1 := by
  have z := (U.slots A.big).2.2.2.2.1
  have h := G.rightKeep_pos
  refine ⟨?_,by grind only⟩
  rw [prices.broad]
  exact Rat.mul_pos (Rat.natCast_pos.mpr (by omega)) (Rat.inv_pos.mpr
    (Rat.natCast_pos.mpr (Nat.succ_pos _)))

variable (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)

noncomputable def offer :=
  B.offer T A.Z.steps (Nat.succ_pos _) (Rat.le_trans (by decide : (0:Rat)≤1)
    (primary_floor_ranges c0).2.2.2.2.2.2) D₀ A.frame.low

structure Enrollment where
  tuple : List (AtomTupleForecast N g 5)
  ordinary : List (BulkColumn N g 5)
  mixed : List (P3Read N g 5)
  count : tuple.length+A.X.hub.length+(ordinary.length+mixed.length)≤N^k
  tuples : ∀ t∈tuple,t.tags.length+1≤Wide ∧ ((N^t.free:Nat):Rat)*t.range≤(Wide:Rat) ∧
    (∀ L∈labelTuples N t.free,t.legal L=true→(t.tagsAt L).Pairwise fun x y=>
      ¬PairWithin (hubIncidence (rosterHome A.X.hub)) (prepRadius A.Z)
        (atomPair (literalPort x.1)) (atomPair (literalPort y.1)))
  orders : ∀ y∈ordinary,y.arity+1≤Wide ∧ y.Calibrated Wide ∧
    y.Far (rosterHome A.X.hub) (prepRadius A.Z)
  mixedRows : ∀ z∈mixed,z.FullBudgets (T.bulkPaint A.Z.steps B.scale) A.Z.reach


variable (L : A.Enrollment (a:=a) (b:=b) B T) (J J₂ : List (Fin g))
    (nJ : J.Nodup) (nJ₂ : J₂.Nodup)
    (allow : Fin g→Fin (hostOrder n)→Bool) (excluded : Fin (hostOrder n)→Fin (hostOrder n)→Bool) (rates : Fin g→Rat)
local notation "O" => (A.offer c0 B T)
local notation "R" => (pathRawMenu (v:=N) J J₂ nJ nJ₂)
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)
local notation "Sk" => (A.S.rawSkeletonRoster A.X allow)

structure Sampled (δ : Rat) where
  m : BulkSelection O
  outer : P3Outer Sk excluded R Paint L.mixed δ G.reserve G.broad rates m.k
  depth : m.d=A.Z.reach
  margin : m.ζ=G.ζ
  old : m.old=A.X.skeletonEdges
  occupied : m.sk=A.X.occupied
  exceptional : m.Z=A.J.pin.exceptional
  radius : m.radius=A.X.bound.radius
  tuples : ∀ t∈L.tuple,Box (scoreOf (t.colorRows (Paint).stock (BulkGauge.state Paint m.d m.k m.ω)) m.σ-
    t.predictedTaggedMass (Paint).bank (Paint).rounds (Paint).stock (allNativePorts N g) (Paint).keepRate)
    (3*δ+((N^t.free:Nat):Rat)*(t.range*((t.tags.length:Rat)*A.Z.loss)))
  columns : ∀ y∈L.ordinary,y.Read Paint m.d m.k m.ω m.σ δ A.Z.loss
  mixed : ∀ t∈L.mixed,Box (scoreOf (outer.extraLate m.d m.ω t) m.σ-
    expectation (probability G.reserve G.broad rates) (coordinates N g) (scoreOf (t.early Paint)))
    (3*δ+A.Z.loss*((List.finRange t.column.count).map fun i=>
      if paidMarks t.markers outer.tape i then (t.column.coeff i).abs else 0).sum)

include a0 prices big in
set_option maxHeartbeats 2000000 in
theorem sample (s : NormalStock n F) (k5 : 5≤k)
    (z : 0<ζ) (δ0 : 0<δ) (δs : δ≤ζ/8) (ps : π≤ζ/8)
    (amount : ∀ i,0≤rates i ∧ rates i≤G.broad) :
    Nonempty (A.Sampled c0 B T L J J₂ nJ nJ₂ allow excluded rates δ) := by
  have count := L.count
  obtain ⟨rails,size,mc,hook,large⟩ := A.sampler_rails c0 a0 big
  have ok := sample_scale_test_count _ _ _ large count
  have rho := A.broad prices
  have r := G.reserve_range
  have outer := A.S.path_early_raw_hook A.X J J₂ nJ nJ₂ allow excluded (8*k) (by omega)
    s.upper Paint L.mixed δ G.reserve G.broad rates δ0 ⟨Rat.le_of_lt r.1,Rat.le_of_lt r.2⟩
    rho.1 rho.2 amount (by omega) (fun z m=>(L.mixedRows z m).1) size hook
  have t (i) (m : i∈L.tuple) := rails.tuple_ready i (L.tuples i m).2.1 (L.tuples i m).1
  have w := (A.sampler_width c0 a0 b).1
  have read (y) (m : y∈L.ordinary) := rails.ordinary_ready Paint A.X.hub rfl B.named
    A.incidence y (L.orders y m).2.1 (L.orders y m).1
  have installed := rails.installed_hub_ready Paint A.X.hub O rfl (A.sampler_hub c0 a0 prices b B)
    A.frame.low (Nat.le_trans (by decide : 3≤6) w.low)
  have verts := G.keeps
  have z0 : 0<G.ζ := prices.zeta.symm ▸ z
  have z1 : G.ζ≤1 := by
    have m := prices.margin; have e := (primary_floor_ranges c0).2.2.2.2.2.1
    simp only [Rat.div_def] at m
    grind only
  have x : π≤ζ := by simp only [Rat.div_def] at ps;grind only
  obtain ⟨m,u,d₁,z₁,o,sk,ex,rad,tu,col,row⟩ :=
    sample_p3_bank (8*k) (sampleScale N) δ δ0 mc A.X.hub Paint O D₀ A.incidence
      A.Z.reach A.Z.steps_pos A.Z.keep A.Z.lo A.Z.loss A.Z.keep_low A.Z.keep_high
      A.Z.lo_pos A.Z.lo_fit A.Z.loss_pos A.Z.gain G.physicalKeep G.slotKeep G.ζ rfl
      verts.1 verts.2.1 verts.2.2.1 verts.2.2.2 z0 z1 B.scale
      (by rw [prices.zeta];exact δs) (by rw [prices.zeta];exact Rat.le_trans A.frame.tape.loss ps)
      A.X.skeletonEdges A.X.occupied A.J.pin.exceptional A.X.bound.radius rfl
      (A.source_bands c0 prices B T x z) Sk excluded R G.reserve G.broad rates
      L.tuple L.ordinary L.mixed outer ok Wide Rat.natCast_nonneg
      (fun i m=>(L.tuples i m).2.1) (fun i m=>(t i m).1)
      (fun i m=>(t i m).2.2) (fun i m=>(t i m).2.1)
      (fun i m=>(installed i m).1) (fun k i m=>(installed i m).2 k)
      read (fun i m=>(L.mixedRows i m).2)
      (fun i m=>(L.orders i m).2.2) (fun i m=>(L.tuples i m).2.2)
  exact ⟨⟨m,u,d₁,z₁,o,sk,ex,rad,tu,col,row⟩⟩

end BHPT.AtomPrep.Parity.PathOpening
