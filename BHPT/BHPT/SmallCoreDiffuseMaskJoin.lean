module
public import BHPT.SmallCoreDiffuseSchedule
public import BHPT.SmallCoreCyclicPools

@[expose] public section

/-! Choose one checked mask and run the actual schedule on that same
mask. The rectangle and rank-intersection certificates are retained,
without an independent re-selection for the schedule. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology
open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells MaskGram
open PaperPressure
variable {F : Family b} {t ρ : Rat} {C : Prepared F t ρ} {T R : Nat}

private theorem cell_observed (W : Fin 21→WeightBook b) (large : 462≤b)
    (mask : Fin b→Fin b→Bool) (s : Task F 21 3) :
    ((s.base (layout b large mask)).length:Rat) =
      rowCount ((CyclicCells.pool b large W s.read.pool).localMask mask)
        s.read.guest := by
  let j := s.read.pool
  let Y := List.finRange b
  have e : localSet j Y=List.finRange (cellSize b j) := by
    unfold localSet
    exact List.filter_eq_self.mpr (fun _ _ => decide_eq_true (List.mem_finRange _))
  have h := real_hit_count large mask s.read.guest j Y (List.nodup_finRange b)
  rw [e] at h
  exact h

theorem mask_and_native_sample (A : Plan C 21 T R)
    (n Q d k : Nat) (large : 462≤b) (Q0 : 0<Q) (d0 : 200000≤d)
    (order : originalGrowingOrder (22*d) Q≤n) (cells : 2*(n/(2*Q))≤22*b)
    (rank : k≤8*(n.log2.log2+2)) (W : Fin 21→WeightBook b)
    (ζ : Rat) (ζ0 : 0≤ζ) (room : ∀ j : Fin 21,(44:Rat)≤ζ*ζ*(cellSize b j:Rat))
    (eps : 2904*((d:Rat)⁻¹)≤ζ*ζ)
    (t0 : 0<t) (big : 1000000≤R) (T0 : 0<T) (ρtiny : ρ≤(1:Rat)/2000)
    (coreCap : ∀ j,(F j).coreCount≤T)
    (tip : ∀ j v,v∈(F j).coreLabels→(tipCount (F j) v:Rat)≤2*ρ*t)
    (micro : ∀ j,1000*R^100*T≤cellSize b j) :
    ∃ ω∈Coins.outcomes (tape b b),
      let P := layout b large (project ω)
      (∀ j,(CyclicCells.pool b large W j).Checked sigma (slack (cellSize b j) d) (project ω)) ∧
      (∀ j,(b:Rat)≤23000*(P.minDenom j:Rat)) ∧
      (∀ j,(99:Rat)/100*sigma*(P.poolSize j:Rat)≤(P.minDenom j:Rat)) ∧
      (∀ (I Y : List (Fin b)),I.Nodup→Y.Nodup→∀ j,
        rowMass I (fun i => SampleFactorial.hitCountIn P i j Y)≤
          sigma*(I.length:Rat)*((P.inPool j Y).length:Rat)+ζ*(P.poolSize j:Rat)*(P.poolSize j:Rat)) ∧
      (∀ I : List (Fin b),I.length=k→I.Nodup→Wide.commonCount I (project ω)≤2*(b:Rat)*sigma^k) ∧
      ∃ run : ForestRun b A.tasks.length,
        SampleFactorial.actualLayout P run (A.tasks.map Task.read) ∧
        ∀ xs,run.Reached xs→∃ E,Trace P (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3)
          A.tasks xs E := by
  obtain ⟨ω,live,checked,small,largeFloor,rectangles,inter⟩ :=
    exact_diffuse_mask_layout b n Q d k large Q0 (by omega) order cells rank W ζ ζ0 room eps
  refine ⟨ω,live,checked,small,largeFloor,rectangles,inter,?_⟩
  let P := layout b large (project ω)
  have size (j : Fin 21) : P.poolSize j=cellSize b j := pool_exact large _ j
  have enough (s : Task F 21 3) :
      (199:Rat)/200*((1:Rat)/1000)*(P.poolSize s.read.pool:Rat)≤((s.base P).length:Rat) := by
    rw [size,cell_observed W large]
    let q := cellSize b s.read.pool
    have measured := ((checked s.read.pool).rows s.read.guest).1
    change sigma*(q:Rat)-(q:Rat)/(d:Rat)≤_ at measured
    have dd : (200000:Rat)≤(d:Rat) := Rat.natCast_le_natCast.mpr d0
    have dp : 0<(d:Rat) := by grind
    have fee : (q:Rat)/(d:Rat)≤(q:Rat)/200000 := by
      apply Rat.le_of_mul_le_mul_right _ dp
      rw [Rat.div_mul_cancel (Rat.ne_of_gt dp)]
      have a := Rat.mul_le_mul_of_nonneg_left dd
        (Rat.mul_nonneg (Rat.natCast_nonneg (a:=q))
          (Rat.le_of_lt (Rat.inv_pos.mpr (by decide +kernel : (0:Rat)<200000))))
      change (q:Rat)/200000*200000≤_ at a
      rw [Rat.div_mul_cancel (by decide +kernel : (200000:Rat)≠0)] at a
      exact a
    change ((1:Rat)/1000)*(q:Rat)-(q:Rat)/(d:Rat)≤_ at measured
    grind
  exact A.realize_on_mask P t0 big T0 ρtiny coreCap tip
    (fun j => by rw [size]; exact cell_balanced b large j)
    (fun j => by rw [size]; exact micro j)
    (fun j => by rw [size]; rfl) (fun s _ => enough s)

/-- Eligibility reads use only guest and pool, not the mass chosen
for the expansion statistic. Transport the same actual draw tree. -/
private theorem actualLayout_reweight {p : Nat} (P : SampleFactorial.PoolLayout b p)
    (f : SampleFactorial.Site b p→SampleFactorial.Site b p)
    (guest : ∀ s,(f s).guest=s.guest) (cell : ∀ s,(f s).pool=s.pool)
    {N : Nat} (run : ForestRun b N) (L : List (SampleFactorial.Site b p))
    (live : SampleFactorial.actualLayout P run L) :
    SampleFactorial.actualLayout P run (L.map f) := by
  induction run generalizing L with
  | finished =>
    cases L with
    | nil => trivial
    | cons _ _ => exact False.elim live
  | @draw N S has nd next ih =>
    cases L with
    | nil => exact False.elim live
    | cons s rest =>
      change P.minDenom s.pool≤S.length ∧
        (∀ x∈S,P.allows s.guest s.pool x=true) ∧
        (∀ a,SampleFactorial.actualLayout P (next a) rest) at live
      change P.minDenom (f s).pool≤S.length ∧
        (∀ x∈S,P.allows (f s).guest (f s).pool x=true) ∧
        (∀ a,SampleFactorial.actualLayout P (next a) (rest.map f))
      rw [guest,cell]
      exact ⟨live.1,live.2.1,fun a => ih a rest (live.2.2 a)⟩

noncomputable def scaleSite {p : Nat} (e : Rat) (e0 : 0<e) (s : SampleFactorial.Site b p) :
    SampleFactorial.Site b p :=
  let v := s.weight/e
  have v0 : 0≤v := Rat.mul_nonneg s.weight0 (Rat.le_of_lt (Rat.inv_pos.mpr e0))
  ⟨s.guest,s.pool,min 1 v,
    by rw [Rat.min_def]; split <;> grind,by rw [Rat.min_def]; split <;> grind⟩

theorem scaleSite_weight {p : Nat} (s : SampleFactorial.Site b p)
    (e : Rat) (e0 : 0<e) (small : s.weight≤e) :
    (scaleSite e e0 s).weight=s.weight/e := by
  have q : s.weight/e≤1 := by
    apply Rat.le_of_mul_le_mul_right _ e0
    rw [Rat.div_mul_cancel (Rat.ne_of_gt e0),Rat.one_mul]
    exact small
  change min (1:Rat) (s.weight/e)=s.weight/e
  rw [Rat.min_def]
  split <;> grind

/-- The existing factorial union bound needs large per-guest sample
mass. Rescaling by the maximum allowed fractional weight, instead of
by the guest's full mean, preserves the same legal adaptive drawing. -/
theorem scaled_actualLayout {p : Nat} (P : SampleFactorial.PoolLayout b p)
    {N : Nat} (run : ForestRun b N) (L : List (SampleFactorial.Site b p))
    (live : SampleFactorial.actualLayout P run L) (e : Rat) (e0 : 0<e) :
    SampleFactorial.actualLayout P run (L.map (scaleSite e e0)) :=
  actualLayout_reweight P (scaleSite e e0) (fun _ => rfl) (fun _ => rfl) run L live

theorem plan_scaled_weight {p : Nat} (A : Plan C p T R) (t0 : 0<t)
    (ρ0 : 0<ρ) (ρtiny : ρ≤(1:Rat)/2)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*t)
    (s : Task F p 3) (hm : s∈A.tasks) :
    (scaleSite (2*ρ) (Rat.mul_pos (by decide +kernel) ρ0) s.read).weight=
      (s.increment 1:Rat)/(2*ρ*t) := by
  have exactW := A.read_exact t0 ρtiny tip s hm
  have cp : s.read.weight≤2*ρ := by
    rw [exactW]
    apply Rat.le_of_mul_le_mul_right _ t0
    rw [Rat.div_mul_cancel (Rat.ne_of_gt t0)]
    obtain ⟨i,u,um,rfl⟩ := (A.task_iff _).mp hm
    have h := tip i u (A.prefix_core _ _ um).1
    change (((A.task i u).increment 1):Rat)≤2*ρ*t
    by_cases e : SiteInventory.good (F i) (A.root i) (C.initial.live i) (t/(T:Rat)) ((R:Rat)^4) u=true
    · simpa [task,sampleTask,read,e,show (1:Fin 3)≠0 by decide] using h
    · have no := Bool.eq_false_iff.mpr e
      simp [task,sampleTask,read,no,show (1:Fin 3)≠0 by decide]
      exact Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt ρ0)) (Rat.le_of_lt t0)
  rw [scaleSite_weight _ _ _ cp,exactW]
  simp only [Rat.div_def,Rat.inv_mul_rev]
  grind

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
