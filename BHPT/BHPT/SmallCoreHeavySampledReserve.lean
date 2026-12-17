module
public import BHPT.SmallCoreHeavyPhases
public import BHPT.SmallCoreHeavyNativeReserve

@[expose] public section

/-! Transport the actual growing prefix through the physical, seed-only
payment. No independence assumption is made about the completed suffix. -/
namespace BHPT.SmallCore.Heavy.Phases
open SafePairs BlockEligibility Chronology Internal SampleFactorial.Tickets
open DiffuseOwner DiffuseOwner.SampleSchedule DiffuseOwner.SampleSchedule.Plan
variable {F : Family b} {T R : Nat} {A : Source F T R} (P : Phases A)
variable {E : State F} (h : FullCore E)

noncomputable def sampleCut (I Y : List (Fin b)) (s : Site F) : Bool :=
  decide (s.2∈P.front s.1 ∧ A.ok s.1 s.2 ∧ s.1∈I ∧ (E.placement s.1).image s.2∉Y)

noncomputable def crossers (I Y : List (Fin b)) : List (Copy h.frames) :=
  (List.finRange (MultiLeaf.tape h.frames).length).filter
    (fun e => P.sampleCut (E:=E) I Y (parentOf h.frames e))

private theorem readback {S X : Ledger F 4} {L : List (Task F 1 4)} {xs : List (Fin b)}
    (run : Trace A.layout .directed S L xs X) (keep : X.block.KeepsOriginal E)
    (sub : L⊆P.stream true) (I Y : List (Fin b)) :
    (mass (L.map PrefixBills.id) (fun s => if P.sampleCut (E:=E) I Y s then tipCount (F s.1) s.2 else 0):Rat)=
      (2*precision R*exactMean F)*(SampleFactorial.originalHits (L.map Task.read) xs I
        (SampleFactorial.complementary Y)).sum := by
  induction run with
  | done => simp [mass,SampleFactorial.originalHits,Rat.mul_zero]
  | step S s L ok x xs X tail ih =>
    let seed := (one A.layout .directed S s ok x).recorded
    have addr := ((tail.keeps_original.trans keep) s.read.guest s.original
      (seed.liveHere ▸ List.mem_cons_self)).2.trans seed.newImage
    have sm := sub List.mem_cons_self
    obtain ⟨i,u,um,rfl⟩ := (P.stream_iff true s).mp sm
    have uf : u∈P.front i := um
    have uu : u∈A.unplaced i := (P.part_sub true i).subset um
    have pos : 0<2*precision R*exactMean F := Rat.mul_pos (Rat.mul_pos (by decide) A.p0) A.t0
    have a : (E.placement i).image u=x := addr
    have step :
        ((if P.sampleCut (E:=E) I Y ⟨i,u⟩ then tipCount (F i) u else 0 : Nat):Rat)=
        (2*precision R*exactMean F)*(if i∈I ∧ x.val∈SampleFactorial.complementary Y
          then (A.read i u).weight else 0) := by
      simp only [sampleCut, uf, a, SampleFactorial.complementary, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq, A.read_exact i u uu, Source.goodTips]
      by_cases ok : A.ok i u = true <;> by_cases iI : i∈I <;> by_cases xY : x.val∈Y <;>
        simp [ok,iI,xY,Rat.div_def,Rat.zero_mul,
          Rat.mul_comm (2*precision R*exactMean F) _]
      rw [← Rat.div_def, Rat.div_mul_cancel (Rat.ne_of_gt pos)]
    have rest := ih keep (fun _ hm => sub (List.mem_cons_of_mem _ hm))
    simp only [mass,List.map_cons,List.sum_cons,Rat.natCast_add,SampleFactorial.originalHits,
      List.zip_cons_cons,Rat.mul_add] at rest ⊢
    rw [rest]
    exact congrArg (·+_) step

/-- The trace's exact weighted count equals the count of original leaf IDs
on the same balanced cut after the suffix, before primary payment. -/
theorem sample_identity {X : Ledger F 4} {xs : List (Fin b)}
    (tr : Trace A.layout .directed A.start (P.stream true) xs X)
    (keep : X.block.KeepsOriginal E) (I Y : List (Fin b)) :
    ((P.crossers h I Y).length:Rat) =
      (2*precision R*exactMean F)*(SampleFactorial.originalHits ((P.stream true).map Task.read)
        xs I (SampleFactorial.complementary Y)).sum := by
  have cover (e : Copy h.frames) (hit : P.sampleCut (E:=E) I Y (parentOf h.frames e)=true) :
      parentOf h.frames e∈(P.stream true).map PrefixBills.id := by
    let s := parentOf h.frames e
    have m : s.2∈P.front s.1 := (of_decide_eq_true hit).1
    exact List.mem_map.mpr ⟨A.task true s.1 s.2,(P.stream_iff _ _).mpr ⟨s.1,s.2,m,rfl⟩,rfl⟩
  unfold crossers
  rw [h.filtered_stock _ (PrefixBills.ids_nodup tr) _ cover]
  exact P.readback tr keep (List.Subset.refl _) I Y

/-- Each guest has an original seeded core at its own host. Since an
internal primary payment only spends tickets with both endpoints equal,
placement injectivity keeps all of its sampled sites unspent. -/
theorem sampled_unspent {X : Ledger F 4} {xs : List (Fin b)}
    (tr : Trace A.layout .directed A.start (P.stream true) xs X)
    (keep : X.block.KeepsOriginal E)
    (home : ∀ i, ∃ u∈A.seed.live i,(A.seed.placement i).image u=i)
    (B : NativePrimary h) (e : Copy h.frames)
    (m : (parentOf h.frames e).2 ∈ P.front (parentOf h.frames e).1) : e∉B.spent := by
  intro spent
  let s := parentOf h.frames e
  obtain ⟨u,um,ui⟩ := home s.1
  obtain ⟨live,addr⟩ := (tr.keeps_original.trans keep) s.1 u um
  have nm := ticket_parent_names h.frames ((at_parent_iff h.frames).mpr (rfl : parentOf h.frames e=s))
  have same : (E.placement s.1).image s.2=(E.placement s.1).image u := by
    have nr : (MultiLeaf.copies h.frames).right e=(E.placement s.1).image s.2 := nm.2
    change (E.placement s.1).image u=(A.seed.placement s.1).image u at addr
    have nl : (MultiLeaf.copies h.frames).left e=s.1 := nm.1
    rw [addr,ui,← nr,←nl]
    exact (B.every_spent_primary e spent).symm
  have eq := (E.placement s.1).injectiveOn (h.parent_live e) live same
  exact (A.off s.1 s.2 ((P.part_sub true s.1).subset m)).2 (eq.symm ▸ um)

theorem sampled_residual_expansion {X : Ledger F 4} {xs : List (Fin b)}
    (tr : Trace A.layout .directed A.start (P.stream true) xs X)
    (keep : X.block.KeepsOriginal E)
    (home : ∀ i, ∃ u∈A.seed.live i,(A.seed.placement i).image u=i)
    (B : NativePrimary h)
    (expand : ∀ I Y : List (Fin b), I.Nodup→Y.Nodup→I.length=Y.length→I.length≤b/2→
      (1:Rat)/5*expansionMass (precision R)*(I.length:Rat)≤
        (SampleFactorial.originalHits ((P.stream true).map Task.read) xs I
          (SampleFactorial.complementary Y)).sum) :
    (residualGraph h.frames B.spent).BalancedExpansion ((1:Rat)/5*sampleAlpha*exactMean F) := by
  intro I Y inod ynod len half
  have sub : P.crossers h I Y ⊆ (residualIDs h.frames B.spent).filter
      (fun e => decide ((MultiLeaf.copies h.frames).left e∈I ∧ (MultiLeaf.copies h.frames).right e∉Y)) := by
    intro e em
    have test := of_decide_eq_true (List.mem_filter.mp em).2
    refine List.mem_filter.mpr ⟨(residual_id_iff h.frames).mpr
      (P.sampled_unspent h tr keep home B e test.1),decide_eq_true test.2.2⟩
  have nd : (P.crossers h I Y).Nodup := (List.nodup_finRange _).filter _
  have d := Rat.natCast_le_natCast.mpr (nd.length_le_of_subset sub)
  rw [P.sample_identity h tr keep] at d
  have w := Rat.mul_le_mul_of_nonneg_left (expand I Y inod ynod len half)
    (Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos (by decide +kernel : (0:Rat)<2) A.p0) A.t0))
  have cancel : expansionMass (precision R)*(2*precision R)=sampleAlpha :=
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos (by decide +kernel) A.p0))
  unfold residualGraph
  rw [crossing_restrict]
  refine Rat.le_trans ?_ (Rat.le_trans w d)
  rw [←cancel]
  grind

theorem sampled_factor {X : Ledger F 4} {xs : List (Fin b)}
    (tr : Trace A.layout .directed A.start (P.stream true) xs X)
    (keep : X.block.KeepsOriginal E)
    (home : ∀ i, ∃ u∈A.seed.live i,(A.seed.placement i).image u=i)
    (B : NativePrimary h)
    (expand : ∀ I Y : List (Fin b), I.Nodup→Y.Nodup→I.length=Y.length→I.length≤b/2→
      (1:Rat)/5*expansionMass (precision R)*(I.length:Rat)≤
        (SampleFactorial.originalHits ((P.stream true).map Task.read) xs I
          (SampleFactorial.complementary Y)).sum)
    (δ : Rat) (δ0 : 0≤δ) (slack : 125*δ≤sampleAlpha)
    (before : (MultiLeaf.copies h.frames).DegreeBand (exactMean F) (δ*exactMean F-(b:Rat))) :
    (residualGraph h.frames B.spent).DegreeBand (exactMean F) (δ*exactMean F) ∧
    Nonempty ((residualGraph h.frames B.spent).Reserve (reserveSize (exactMean F))) := by
  have band := B.residual_degree_band _ _ before
  rw [B.paid_ids,Rat.sub_add_cancel] at band
  have b2 : 2≤b := by have h:=A.wide;omega
  have t0 := Rat.le_of_lt A.t0
  refine ⟨band,?_⟩
  exact (residualGraph h.frames B.spent).paper_reserve b2 (exactMean F) δ
    ((1:Rat)/5*sampleAlpha) ((13:Rat)/20) (20*δ) (reserveSize (exactMean F))
    t0 (by decide +kernel) δ0 (by decide +kernel) (Rat.mul_nonneg (by decide +kernel) δ0)
    (reserve_size_lower _ t0) (by grind) (by grind) band (P.sampled_residual_expansion h tr keep home B expand)

end BHPT.SmallCore.Heavy.Phases
