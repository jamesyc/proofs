module
public import BHPT.PathProgramSampler
public import BHPT.PathProgramInventory

@[expose] public section

/-! The reserve, physical graph stars, three groups of free columns,
early B panel tests, prior anchor watchers and mixed endpoint tests all
refer to one joint raw tape, fixed before any adaptive host choices. -/
namespace BHPT.AtomPrep.Parity.Program
open Coins Nibble Decomp PathCase PathCase.RawThin PinMerge
variable {g K w l v n c : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l v) (X : S.D.Scaffold (hostOrder n))

/-- Install raw physical adjacency and both old B panel families on the
same P3 tape, measured by the actual fixed-skeleton parent occurrence cap. -/
theorem path_full_raw_hook (J₀ J₁ J₂ : List (Fin g)) (n₀ : J₀.Nodup) (n₁ : J₁.Nodup)
    (n₂ : J₂.Nodup) (J : List (Fin g)) (nJ : J.Nodup)
    (allow : Fin g→Fin (hostOrder n)→Bool) (excluded : Fin (hostOrder n)→Fin (hostOrder n)→Bool)
    (K₀ : Nat) (exp : 89≤K₀) (few : g≤2*(hostOrder n))
    (P : BulkPaint (hostOrder n) g c) (marks : List (P3Read (hostOrder n) g c))
    (δ q ρ : Rat) (p : Fin g→Rat) (δ0 : 0<δ) (q01 : 0≤q∧q≤1)
    (ρ0 : 0<ρ) (ρ1 : ρ≤1) (ps : ∀ i,0≤p i ∧ p i≤ρ)
    (track : marks.length≤(sampleScale (hostOrder n))^K₀)
    (markerBudgets : ∀ z∈marks,VerifiedReadBudget (coordinates (hostOrder n) g) (z.early P) (sampleScale (hostOrder n)))
    (size : 2*(X.columnCap+1)≤(sampleScale (hostOrder n))^2)
    (big : hookCutoff (K₀+1) 9 4 δ≤hostOrder n) :
    OuterKeepHook (hostOrder n) g K₀ (sampleScale (hostOrder n)) (keepLaw q ρ) δ
      (P3Outer (S.rawSkeletonRoster X allow) excluded (fullRawMenu J₀ J₁ J₂ n₀ n₁ n₂ J nJ) P marks δ q ρ p) := by
  have v16 := Nat.le_trans (Nat.le_max_left ..) big
  have pop : (S.rawSkeletonRoster X allow).count≤4*(hostOrder n) := by
    exact Nat.le_trans (S.raw_skeleton_count X allow) (by omega)
  exact p3_outer_hook (S.rawSkeletonRoster X allow) excluded K₀ 9 4 (2*(X.columnCap+1))
    (by decide) (by decide) (by omega) δ q ρ p δ0 q01 ρ0 ρ1 ps
    (fullRawMenu J₀ J₁ J₂ n₀ n₁ n₂ J nJ) (full_sample_size J₀ J₁ J₂ n₀ n₁ n₂ J nJ v16 few K₀ exp)
    (full_rank J₀ J₁ J₂ n₀ n₁ n₂ J nJ) pop (by omega)
    (fun x=>Nat.le_trans (S.raw_skeleton_parent X allow x) (by omega))
    (fun i=>Nat.le_trans (S.raw_skeleton_guest X allow i) (by omega))
    size big P marks track markerBudgets

end BHPT.AtomPrep.Parity.Program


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


variable (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
variable (L : A.Enrollment (a:=a) (b:=b) B T) (J₀ J₁ J₂ : List (Fin g))
    (n₀ : J₀.Nodup) (n₁ : J₁.Nodup) (n₂ : J₂.Nodup) (J : List (Fin g)) (nJ : J.Nodup)
    (allow : Fin g→Fin (hostOrder n)→Bool) (excluded : Fin (hostOrder n)→Fin (hostOrder n)→Bool) (rates : Fin g→Rat)
local notation "O" => (A.offer c0 B T)
local notation "R" => (fullRawMenu (v:=N) J₀ J₁ J₂ n₀ n₁ n₂ J nJ)
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)
local notation "Sk" => (A.S.rawSkeletonRoster A.X allow)

structure WholeSample (δ : Rat) where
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
theorem sample_whole (s : NormalStock n F) (k12 : 12≤k)
    (full : hookCutoff (8*k+1) 9 4 δ≤N)
    (z : 0<ζ) (δ0 : 0<δ) (δs : δ≤ζ/8) (ps : π≤ζ/8)
    (amount : ∀ i,0≤rates i ∧ rates i≤G.broad) :
    Nonempty (A.WholeSample c0 B T L J₀ J₁ J₂ n₀ n₁ n₂ J nJ allow excluded rates δ) := by
  have count := L.count
  obtain ⟨rails,size,mc,_,large⟩ := A.sampler_rails c0 a0 big
  have ok := sample_scale_test_count _ _ _ large count
  have rho := A.broad prices
  have r := G.reserve_range
  have outer := A.S.path_full_raw_hook A.X J₀ J₁ J₂ n₀ n₁ n₂ J nJ allow excluded (8*k) (by omega)
    s.upper Paint L.mixed δ G.reserve G.broad rates δ0 ⟨Rat.le_of_lt r.1,Rat.le_of_lt r.2⟩
    rho.1 rho.2 amount (by omega) (fun z m=>(L.mixedRows z m).1) size full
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
