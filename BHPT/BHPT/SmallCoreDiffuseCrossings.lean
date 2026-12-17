module
public import BHPT.SmallCoreDiffuseInternalRows

@[expose] public section

/-! The actual expanding prefix of the guarded draw purchases a
balanced cut on the original, unpaid copies. The prefix need not be
repeated, retagged or resampled when the core is completed. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology Internal SampleFactorial.Tickets
variable {F : Family b} {ρ : Rat} {C : Prepared F (exactMean F) ρ} {T R : Nat}
variable (A : Plan C 21 T R)
variable {E : Ledger F 3} (h : FullCore E.block)

noncomputable def sampleCut (E : Ledger F 3) (I Y : List (Fin b)) (s : Site F) : Bool :=
  decide (s.2∈A.goodList s.1 ∧ s.1∈I ∧ (E.block.placement s.1).image s.2∉Y)

noncomputable def sampledCrossers (I Y : List (Fin b)) : List (Copy h.frames) :=
  (List.finRange (MultiLeaf.tape h.frames).length).filter
    (fun e => A.sampleCut E I Y (parentOf h.frames e))

private theorem sample_value (E : Ledger F 3) (I Y : List (Fin b))
    (t0 : 0<exactMean F) (ρ0 : 0<ρ) (ρtiny : ρ≤(1:Rat)/2)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (s : Task F 21 3) (hm : s∈A.tasks) :
    let c := (scaleSite (2*ρ) (Rat.mul_pos (by decide +kernel) ρ0) s.read)
    ((if A.sampleCut E I Y (PrefixBills.id s) then tipCount (F s.read.guest) s.original else 0 : Nat):Rat)=
      2*ρ*exactMean F*(if c.guest∈I ∧ (E.block.placement s.read.guest).image s.original∈SampleFactorial.complementary Y
        then c.weight else 0) := by
  let z := 2*ρ*exactMean F
  have pos : 0<z := Rat.mul_pos (Rat.mul_pos (by decide +kernel) ρ0) t0
  have hit := A.plan_scaled_weight t0 ρ0 ρtiny tip s hm
  have cancel := Rat.div_mul_cancel (a:=(s.increment 1:Rat)) (Rat.ne_of_gt pos)
  rw [Rat.mul_comm] at cancel
  have coreHit : (s.increment 1)=(if s.original∈A.goodList s.read.guest then
      tipCount (F s.read.guest) s.original else 0) := by
    obtain ⟨i,u,hu,rfl⟩ := (A.task_iff s).mp hm
    change (if SiteInventory.good (F i) (A.root i) (C.initial.live i)
      (exactMean F/(T:Rat)) ((R:Rat)^4) u then tipCount (F i) u else 0)=
        (if u∈A.goodList i then tipCount (F i) u else 0)
    simp [goodList,List.mem_filter,hu]
  let x := (E.block.placement s.read.guest).image s.original
  have rel : x∈SampleFactorial.complementary Y↔x∉Y := by
    simp [SampleFactorial.complementary,List.mem_finRange]
  dsimp only
  rw [hit]
  change ((if decide (s.original∈A.goodList s.read.guest ∧ s.read.guest∈I ∧ x∉Y) then
      tipCount (F s.read.guest) s.original else 0 : Nat):Rat)=
    z*(if s.read.guest∈I ∧ x∈SampleFactorial.complementary Y then (s.increment 1:Rat)/z else 0)
  simp only [rel,decide_eq_true_eq]
  by_cases yes : s.read.guest∈I ∧ x∉Y
  · rw [ite_eq_left yes,cancel,coreHit]
    simp [yes]
  · simp [yes,Rat.mul_zero]

private theorem sample_readback {Q : SampleFactorial.PoolLayout b 21} {mode : Mode b}
    {S X : Ledger F 3} {L : List (Task F 21 3)} {xs : List (Fin b)}
    (E : Ledger F 3) (I Y : List (Fin b))
    (t0 : 0<exactMean F) (ρ0 : 0<ρ) (ρtiny : ρ≤(1:Rat)/2)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (run : Trace Q mode S L xs X) (sub : L⊆A.tasks) (keep : X.block.KeepsOriginal E.block) :
    (mass (L.map PrefixBills.id) (fun s => if A.sampleCut E I Y s then tipCount (F s.1) s.2 else 0):Rat)=
      2*ρ*exactMean F*(SampleFactorial.originalHits
        ((L.map Task.read).map (scaleSite (2*ρ) (Rat.mul_pos (by decide +kernel) ρ0))) xs I
        (SampleFactorial.complementary Y)).sum := by
  induction run with
  | done => simp [mass,SampleFactorial.originalHits,Rat.mul_zero]
  | step S s L ok a xs X tail ih =>
    let seed := (one Q mode S s ok a).recorded
    have addr := ((tail.keeps_original.trans keep) s.read.guest s.original
      (seed.liveHere ▸ List.mem_cons_self)).2.trans seed.newImage
    have step := A.sample_value E I Y t0 ρ0 ρtiny tip s (sub List.mem_cons_self)
    dsimp only at step
    rw [addr] at step
    have rest := ih (fun _ hm => sub (List.mem_cons_of_mem s hm)) keep
    simp only [mass,List.map_cons,List.sum_cons,Rat.natCast_add,SampleFactorial.originalHits,
      List.zip_cons_cons,Rat.mul_add] at rest ⊢
    rw [rest]
    exact congrArg (·+_) step

/-- Exact cut identity for each guest set and excluded host set, with
no size conditions. Multiplicities are the original pending leaves. -/
theorem native_sample_identity {Q : SampleFactorial.PoolLayout b 21} {mode : Mode b}
    {S X : Ledger F 3} {xs : List (Fin b)}
    (t0 : 0<exactMean F) (ρ0 : 0<ρ) (ρtiny : ρ≤(1:Rat)/2)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (run : Trace Q mode S A.tasks xs X) (keep : X.block.KeepsOriginal E.block)
    (I Y : List (Fin b)) :
    ((A.sampledCrossers h I Y).length:Rat)=
      2*ρ*exactMean F*(SampleFactorial.originalHits (A.scaledReads ρ0) xs I
        (SampleFactorial.complementary Y)).sum := by
  have cover (e : Copy h.frames) (he : A.sampleCut E I Y (parentOf h.frames e)=true) :
      parentOf h.frames e∈A.tasks.map PrefixBills.id := by
    let s := parentOf h.frames e
    have gm : s.2∈A.goodList s.1 := (of_decide_eq_true he).1
    exact List.mem_map.mpr ⟨A.task s.1 s.2,
      (A.task_iff _).mpr ⟨s.1,s.2,(List.mem_filter.mp gm).1,rfl⟩,rfl⟩
  unfold sampledCrossers
  rw [h.filtered_stock _ (PrefixBills.ids_nodup run) _ cover]
  exact A.sample_readback E I Y t0 ρ0 ρtiny tip run (List.Subset.refl _) keep

/-- Internal payments may delete arbitrary copies outside the true
sample. No abstract tagged roster or unphysical expansion test is
needed on the surviving copy graph. -/
theorem native_residual_expansion {Q : SampleFactorial.PoolLayout b 21} {mode : Mode b}
    {S X : Ledger F 3} {xs : List (Fin b)}
    (t0 : 0<exactMean F) (ρ0 : 0<ρ) (ρtiny : ρ≤(1:Rat)/2)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (run : Trace Q mode S A.tasks xs X) (keep : X.block.KeepsOriginal E.block)
    (expand : ∀ I Y : List (Fin b), I.Nodup→Y.Nodup→I.length=Y.length→I.length≤b/2→
      (1:Rat)/5*expansionMass ρ*(I.length:Rat)≤
        (SampleFactorial.originalHits (A.scaledReads ρ0) xs I (SampleFactorial.complementary Y)).sum)
    (spent : List (Copy h.frames)) (clear : ∀ e∈spent,(A.nativeRows h).sample e=false) :
    (residualGraph h.frames spent).BalancedExpansion ((1:Rat)/5*sampleAlpha*exactMean F) := by
  intro I Y inod ynod len half
  have sub : A.sampledCrossers h I Y ⊆ (residualIDs h.frames spent).filter
      (fun e => decide ((MultiLeaf.copies h.frames).left e∈I ∧ (MultiLeaf.copies h.frames).right e∉Y)) := by
    intro e em
    have test := of_decide_eq_true (List.mem_filter.mp em).2
    refine List.mem_filter.mpr ⟨(residual_id_iff h.frames).mpr ?_,decide_eq_true test.2⟩
    intro used
    have yes : (A.nativeRows h).sample e=true := decide_eq_true test.1
    exact Bool.false_ne_true ((clear e used).symm.trans yes)
  have nd : (A.sampledCrossers h I Y).Nodup := (List.nodup_finRange _).filter _
  have d := Rat.natCast_le_natCast.mpr (nd.length_le_of_subset sub)
  rw [A.native_sample_identity h t0 ρ0 ρtiny tip run keep] at d
  have w := Rat.mul_le_mul_of_nonneg_left (expand I Y inod ynod len half)
    (Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos (by decide +kernel : (0:Rat)<2) ρ0) t0))
  have cancel : expansionMass ρ*(2*ρ)=sampleAlpha :=
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos (by decide +kernel) ρ0))
  unfold residualGraph
  rw [crossing_restrict]
  refine Rat.le_trans ?_ (Rat.le_trans w d)
  rw [←cancel]
  grind

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
