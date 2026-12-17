module
public import BHPT.SmallCoreAssistedLargePayment
public import BHPT.SmallCoreAssistedClosedState

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.LargeAssistedSource
open Assisted DiffuseOwner
variable {T : Tree} {n b K q p m : Nat} {U : EligibleSource T n b K q}
  (X : LargeAssistedSource U p m)

@[simp] theorem seed_outside (H : Graph w) (out a c : Fin w) (ha : out≠a) (hc : out≠c) (ac : a≠c) :
    (X.seed H out a c ha hc ac).image X.outside=out := by simp [seed]

@[simp] theorem seed_left (H : Graph w) (out a c : Fin w) (ha : out≠a) (hc : out≠c) (ac : a≠c) :
    (X.seed H out a c ha hc ac).image X.main.g₀=a := by
  have nd := X.fixed_distinct
  change [X.outside,X.main.g₀,X.main.g₁].Nodup at nd
  have ne := (List.nodup_cons.mp nd).1
  have diff : X.main.g₀≠X.outside := fun h => ne (List.mem_cons.mpr (.inl h.symm))
  simp [seed,diff]

@[simp] theorem seed_right (H : Graph w) (out a c : Fin w) (ha : out≠a) (hc : out≠c) (ac : a≠c) :
    (X.seed H out a c ha hc ac).image X.main.g₁=c := by
  have nd := X.fixed_distinct
  change [X.outside,X.main.g₀,X.main.g₁].Nodup at nd
  have ne₀ := (List.nodup_cons.mp nd).1
  have ne₁ := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
  have a' : X.main.g₁≠X.outside := fun h => ne₀ (List.mem_cons_of_mem _ (List.mem_singleton.mpr h.symm))
  have b' : X.main.g₁≠X.main.g₀ := fun h => ne₁ (List.mem_singleton.mpr h.symm)
  simp [seed,a',b']

theorem main_or_donor (u : Fin T.order) (um : u∈finalLive X.fixed X.steps) :
    u∈X.fixed++X.main.centers ∨ u∈donorSites X.steps := by
  rw [finalLive,List.map_reverse,List.mem_append,List.mem_reverse] at um
  rcases um with moves|fixed
  · rcases (roster_split X.steps u).mp moves with center|donor
    · exact Or.inl (List.mem_append_right _ (X.sample_roster.mem_iff.mp center))
    · exact Or.inr donor
  · exact Or.inl (List.mem_append_left _ fixed)

theorem main_pool_independent (u v : Fin T.order) (uM : u∈X.fixed++X.main.centers)
    (vM : v∈X.fixed++X.main.centers) : ¬T.graph.Adj u v := by
  have sub (x : Fin T.order) (xm : x∈X.fixed++X.main.centers) : x∈U.roster := by
    apply X.source
    change x∈X.fixed++(X.main.centers++X.selected)
    exact (List.mem_append.mp xm).elim
      (fun h => List.mem_append_left _ h) (fun h => List.mem_append_right _ (List.mem_append_left _ h))
  exact U.independent _ (sub _ uM) _ (sub _ vM)

theorem prefix_core_disjoint {A : Graph w} (f : PartialEmbedding T.graph A (finalLive X.fixed X.steps))
    (Q C W : List (Fin w)) (donor : ∀ u∈donorSites X.steps,f.image u∈W)
    (apart : ∀ y∈W,y∉Q++C) :
    ∀ e∈f.payment (fun _ => true),e∉(cutZone Q C).edges := by
  intro e paid body
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp paid
  have src := PartialEmbedding.mem_ownedSource.mp s.property
  have on := clique_iff_onPanel.mp (mem_debitForest.mp body).1
  rcases f.transport_ends s with ⟨a₀,a₁⟩|⟨a₀,a₁⟩
  · have ma := (X.main_or_donor _ src.2.1).resolve_right (fun h => apart _ (donor _ h) (a₀ ▸ on.1))
    have mb := (X.main_or_donor _ src.2.2.1).resolve_right (fun h => apart _ (donor _ h) (a₁ ▸ on.2))
    exact X.main_pool_independent _ _ ma mb ⟨s.val,src.1,.inl ⟨rfl,rfl⟩⟩
  · have ma := (X.main_or_donor _ src.2.1).resolve_right (fun h => apart _ (donor _ h) (a₀ ▸ on.2))
    have mb := (X.main_or_donor _ src.2.2.1).resolve_right (fun h => apart _ (donor _ h) (a₁ ▸ on.1))
    exact X.main_pool_independent _ _ ma mb ⟨s.val,src.1,.inl ⟨rfl,rfl⟩⟩

/-- One fully checked larger-case guarded advance, from the actual
live prefix, the same dated guard stock, and concrete tested room.
The favorable random outcome is constructed; no concentration
or favorable-host hypothesis occurs in the statement. -/
theorem actual_large_step_ranged {Q C W : List (Fin w)} {E : List (Edge w)}
    (out a c : Fin w) (outC : out∈C) (ap : ∀ y∈C,y∉Q)
    (ha : out≠a) (hc : out≠c) (ac : a≠c)
    (qa : a∈Q) (qc : c∈Q)
    (outsideW : ∀ y∈W,y∉Q++C)
    (past : DirectedSystem w) (nl : noLoops past)
    (future : List (Fin w×Fin w)) (r : Nat)
    (state : GuardRun ((a,c)::future) past p r)
    (pairsND : (pairHeads ((a,c)::future)).Nodup) (pairsInside : pairHeads future⊆Q)
    (floor cLoss dLoss fLoss : Nat) (wBan : List (Fin w))
    (extraBan : List (Fin w))
    (room : Room Q W ((pairHeads ((a,c)::future)++busyForest (tailBills past) (p/3))++extraBan) wBan
      floor X.main.centers.length X.steps.length X.fixed.length cLoss dLoss fLoss)
    (positive : 0<floor) (enough : 65*p≤100*floor)
    (scale : 9*(r+future.length)≤p) (big : 1000000≤p) (Klarge : 3000000000≤K)
    (qlen : Q.length=p)
    (coolOut : neverCenter past out)
    (toQ : ∀ y∈W,(targetsInto E Q y).length≤cLoss)
    (toW : ∀ y∈W,(targetsInto E W y).length≤dLoss)
    (QW : ∀ y∈Q,(targetsInto E W y).length≤dLoss)
    (leftW : (targetsInto E W a).length≤fLoss) (rightW : (targetsInto E W c).length≤fLoss)
    (outW : (targetsInto E W out).length≤fLoss)
    (fresh : ∀ e∈E,e∉(cutZone Q C).edges) :
    ∃ f : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E)
        (finalLive X.fixed X.steps),
    ∃ F : DirectedSystem w,∃ loop : noLoops F,∃ extra,
      ∃ next : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E)
        (finalLive X.fixed X.steps++extra),
        GuardRun future (past++F) p (r+1) ∧ (orientedDebit F loop).Nodup ∧
        orientedDebit F loop⊆(debitForest (cutZone Q C) (orientedDebit past nl)).edges ∧
        orientedDebit F loop⊆(cliqueZone (Q++[out])).edges ∧
        (orientedDebit F loop).length≤p ∧
        (∀ x∈Q,∃ e∈orientedDebit F loop,endpoint e x) ∧
        (∃ e∈orientedDebit F loop,endpoint e out) ∧
        (∀ u∈finalLive X.fixed X.steps,next.image u=f.image u) ∧
        (∀ e∈f.payment (fun _ => true),e∉(cutZone Q C).edges) ∧
        (∀ u∈X.main.centers,f.image u∉extraBan) ∧
        (∀ u∈donorSites X.steps,f.image u∈W ∧ f.image u∉wBan) ∧
        f.image X.outside=out ∧ f.image X.main.g₀=a ∧ f.image X.main.g₁=c ∧
        (∀ u∈X.main.centers,f.image u∈Q) ∧
        Nonempty (PaidOriginal f F extra next) := by
  let base := debitForest (Edge.graphComplete w) E
  let seed := X.seed base out a c ha hc ac
  let qBan := (pairHeads ((a,c)::future)++busyForest (tailBills past) (p/3))++extraBan
  have fix (u : Fin T.order) (um : u∈X.fixed) : (targetsInto E W (seed.image u)).length≤fLoss := by
    change u∈[X.outside,X.main.g₀,X.main.g₁] at um
    rcases List.mem_cons.mp um with rfl|um
    · simpa only [seed,seed_outside] using outW
    · rcases List.mem_cons.mp um with rfl|um
      · simpa only [seed,seed_left] using leftW
      · rw [List.eq_of_mem_singleton um]
        simpa only [seed,seed_right] using rightW
  obtain ⟨R,stock,addresses⟩ := X.run_prefix E Q W qBan wBan out a c ha hc ac floor cLoss dLoss fLoss
    room positive toQ toW QW fix
  have narrower : GuardRun future past p r :=
    ⟨fun u h => state.never u (List.mem_cons_of_mem _ h),fun u h => state.split u (List.mem_cons_of_mem _ h),
      state.outgoing,state.incoming,state.mass⟩
  have nd := (List.nodup_cons.mp (List.nodup_cons.mp pairsND).2).2
  obtain ⟨f,kept,centers,donors,fav⟩ := X.main.favorable_guard_core seed R X.sample_roster floor
    stock addresses qlen room.qNodup narrower nl nd pairsInside (by omega) (by omega) enough
  have fa := (kept X.main.g₀ (List.mem_cons_of_mem _ List.mem_cons_self)).trans
    (X.seed_left base out a c ha hc ac)
  have fc := (kept X.main.g₁ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).trans
    (X.seed_right base out a c ha hc ac)
  have fo := (kept X.outside List.mem_cons_self).trans (X.seed_outside base out a c ha hc ac)
  have quiet (u : Fin T.order) (um : u∈X.main.centers) : f.image u∉pairHeads future :=
    fun h => (centers u um).2 (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))
  have cool (u : Fin T.order) (um : u∈X.main.centers) : outDegree past (f.image u)<p/3 :=
    unused_tails _ _ (fun h => (centers u um).2 (List.mem_append_left _ (List.mem_append_right _ h)))
  have donor (u : Fin T.order) (um : u∈donorSites X.steps) : f.image u∈W := (donors u um).1
  have away (y : Fin w) (yw : y∈W) : y∉Q := fun h => outsideW y yw (List.mem_append_left _ h)
  have freeOut : outDegree past (f.image X.outside)<p/3 := by
    rw [fo,show outDegree past out=0 from zero_usage past out coolOut]
    omega
  obtain ⟨F,l,extra,next,guards,nf,supp,scope,len,hits,outer,keep,paid⟩ :=
    X.pay_large_prefix_scoped f past nl a c future r state qa qc fa fc (fun u h => (centers u h).1)
      donor away (fo.symm ▸ outC) ap pairsND pairsInside quiet cool freeOut room.qNodup qlen scale big Klarge fresh fav
  exact ⟨f,F,l,extra,next,guards,nf,supp,fo ▸ scope,len,hits,fo ▸ outer,keep,
    X.prefix_core_disjoint f Q C W donor outsideW,
    (fun u uh h => (centers u uh).2 (List.mem_append_right _ h)),donors,fo,fa,fc,(fun u h => (centers u h).1),paid⟩

theorem actual_large_step_scoped {Q C W : List (Fin w)} {E : List (Edge w)}
    (out a c : Fin w) (outC : out∈C) (ap : ∀ y∈C,y∉Q)
    (ha : out≠a) (hc : out≠c) (ac : a≠c)
    (qa : a∈Q) (qc : c∈Q)
    (outsideW : ∀ y∈W,y∉Q++C)
    (past : DirectedSystem w) (nl : noLoops past)
    (future : List (Fin w×Fin w)) (r : Nat)
    (state : GuardRun ((a,c)::future) past p r)
    (pairsND : (pairHeads ((a,c)::future)).Nodup) (pairsInside : pairHeads future⊆Q)
    (floor cLoss dLoss fLoss : Nat) (wBan : List (Fin w))
    (extraBan : List (Fin w))
    (room : Room Q W ((pairHeads ((a,c)::future)++busyForest (tailBills past) (p/3))++extraBan) wBan
      floor X.main.centers.length X.steps.length X.fixed.length cLoss dLoss fLoss)
    (positive : 0<floor) (enough : 65*p≤100*floor)
    (scale : 9*(r+future.length)≤p) (big : 1000000≤p) (Klarge : 3000000000≤K)
    (qlen : Q.length=p)
    (coolOut : neverCenter past out)
    (toQ : ∀ y∈W,(targetsInto E Q y).length≤cLoss)
    (toW : ∀ y∈W,(targetsInto E W y).length≤dLoss)
    (QW : ∀ y∈Q,(targetsInto E W y).length≤dLoss)
    (leftW : (targetsInto E W a).length≤fLoss) (rightW : (targetsInto E W c).length≤fLoss)
    (outW : (targetsInto E W out).length≤fLoss)
    (fresh : ∀ e∈E,e∉(cutZone Q C).edges) :
    ∃ f : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E)
        (finalLive X.fixed X.steps),
    ∃ F : DirectedSystem w,∃ loop : noLoops F,∃ extra,
      ∃ next : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E)
        (finalLive X.fixed X.steps++extra),
        GuardRun future (past++F) p (r+1) ∧ (orientedDebit F loop).Nodup ∧
        orientedDebit F loop⊆(debitForest (cutZone Q C) (orientedDebit past nl)).edges ∧
        orientedDebit F loop⊆(cliqueZone (Q++[out])).edges ∧
        (orientedDebit F loop).length≤p ∧
        (∀ x∈Q,∃ e∈orientedDebit F loop,endpoint e x) ∧
        (∃ e∈orientedDebit F loop,endpoint e out) ∧
        (∀ u∈finalLive X.fixed X.steps,next.image u=f.image u) ∧
        (∀ e∈f.payment (fun _ => true),e∉(cutZone Q C).edges) ∧
        (∀ u∈X.main.centers,f.image u∉extraBan) ∧
        (∀ u∈donorSites X.steps,f.image u∈W ∧ f.image u∉wBan) ∧
        Nonempty (PaidOriginal f F extra next) := by
  obtain ⟨f,F,l,extra,next,guards,nf,supp,scope,len,hits,outer,keep,split,ban,donor,_,_,_,_,paid⟩ :=
    X.actual_large_step_ranged out a c outC ap ha hc ac qa qc outsideW past nl future r state
      pairsND pairsInside floor cLoss dLoss fLoss wBan extraBan room positive enough scale big Klarge
      qlen coolOut toQ toW QW leftW rightW outW fresh
  exact ⟨f,F,l,extra,next,guards,nf,supp,scope,len,hits,outer,keep,split,ban,donor,paid⟩

/-- Compatibility projection for clients interested only in whole
cut support rather than the single outside address. -/
theorem actual_large_step {Q C W : List (Fin w)} {E : List (Edge w)}
    (out a c : Fin w) (outC : out∈C) (ap : ∀ y∈C,y∉Q)
    (ha : out≠a) (hc : out≠c) (ac : a≠c)
    (qa : a∈Q) (qc : c∈Q)
    (outsideW : ∀ y∈W,y∉Q++C)
    (past : DirectedSystem w) (nl : noLoops past)
    (future : List (Fin w×Fin w)) (r : Nat)
    (state : GuardRun ((a,c)::future) past p r)
    (pairsND : (pairHeads ((a,c)::future)).Nodup) (pairsInside : pairHeads future⊆Q)
    (floor cLoss dLoss fLoss : Nat) (wBan : List (Fin w))
    (extraBan : List (Fin w))
    (room : Room Q W ((pairHeads ((a,c)::future)++busyForest (tailBills past) (p/3))++extraBan) wBan
      floor X.main.centers.length X.steps.length X.fixed.length cLoss dLoss fLoss)
    (positive : 0<floor) (enough : 65*p≤100*floor)
    (scale : 9*(r+future.length)≤p) (big : 1000000≤p) (Klarge : 3000000000≤K)
    (qlen : Q.length=p)
    (coolOut : neverCenter past out)
    (toQ : ∀ y∈W,(targetsInto E Q y).length≤cLoss)
    (toW : ∀ y∈W,(targetsInto E W y).length≤dLoss)
    (QW : ∀ y∈Q,(targetsInto E W y).length≤dLoss)
    (leftW : (targetsInto E W a).length≤fLoss) (rightW : (targetsInto E W c).length≤fLoss)
    (outW : (targetsInto E W out).length≤fLoss)
    (fresh : ∀ e∈E,e∉(cutZone Q C).edges) :
    ∃ f : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E)
        (finalLive X.fixed X.steps),
    ∃ F : DirectedSystem w,∃ loop : noLoops F,∃ extra,
      ∃ next : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E)
        (finalLive X.fixed X.steps++extra),
        GuardRun future (past++F) p (r+1) ∧ (orientedDebit F loop).Nodup ∧
        orientedDebit F loop⊆(debitForest (cutZone Q C) (orientedDebit past nl)).edges ∧
        (orientedDebit F loop).length≤p ∧
        (∀ x∈Q,∃ e∈orientedDebit F loop,endpoint e x) ∧
        (∃ e∈orientedDebit F loop,endpoint e out) ∧
        (∀ u∈finalLive X.fixed X.steps,next.image u=f.image u) ∧
        (∀ e∈f.payment (fun _ => true),e∉(cutZone Q C).edges) ∧
        (∀ u∈X.main.centers,f.image u∉extraBan) ∧
        (∀ u∈donorSites X.steps,f.image u∈W ∧ f.image u∉wBan) ∧
        Nonempty (PaidOriginal f F extra next) := by
  obtain ⟨f,F,l,extra,next,guards,nf,supp,_,len,hits,outer,keep,split,ban,donor,paid⟩ :=
    X.actual_large_step_scoped out a c outC ap ha hc ac qa qc outsideW past nl future r state
      pairsND pairsInside floor cLoss dLoss fLoss wBan extraBan room positive enough scale big Klarge
      qlen coolOut toQ toW QW leftW rightW outW fresh
  exact ⟨f,F,l,extra,next,guards,nf,supp,len,hits,outer,keep,split,ban,donor,paid⟩

end BHPT.SmallCore.ExceptionalSelected.LargeAssistedSource
