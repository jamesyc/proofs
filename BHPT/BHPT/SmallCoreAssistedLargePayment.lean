module
public import BHPT.SmallCoreAssistedLargePending
public import BHPT.SmallCoreAssistedFlexiblePay
public import BHPT.SmallCoreAssistedPeelJoin

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.LargeAssistedSource
open Classical Assisted DiffuseOwner
variable {T : Tree} {n b K q p m : Nat} {U : EligibleSource T n b K q}
  (X : LargeAssistedSource U p m)

theorem prefix_core : finalLive X.fixed X.steps⊆T.coreLabels := by
  intro u um
  rw [finalLive,List.map_reverse,List.mem_append,List.mem_reverse,X.steps_sites] at um
  exact um.elim (fun h => (List.mem_filter.mp ((orderedForest_perm T X.main.root _).mem_iff.mp h)).1)
    (fun h => U.core (X.source (List.mem_append_left (X.main.centers++X.selected) h)))

theorem centers_old : (X.main.g₀::X.main.g₁::X.main.centers)⊆finalLive X.fixed X.steps := by
  intro u um
  rw [finalLive,List.map_reverse,List.mem_append,List.mem_reverse,X.steps_sites]
  rcases List.mem_cons.mp um with eq|um
  · subst u
    exact .inr (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases List.mem_cons.mp um with eq|um
    · subst u
      exact .inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact .inl ((orderedForest_perm T X.main.root _).mem_iff.mpr (X.center_in_prefix um))

theorem prefix_occupied {H : Graph w}
    (f : PartialEmbedding T.graph H (finalLive X.fixed X.steps)) {Q W : List (Fin w)}
    
    (outside : f.image X.outside∉Q) (donor : ∀ u∈donorSites X.steps,f.image u∈W)
    (apart : ∀ y∈W,y∉Q) :
    ∀ y∈Q,y∈(finalLive X.fixed X.steps).map f.image ↔
      y∈(X.main.g₀::X.main.g₁::X.main.centers).map f.image := by
  intro y yq
  constructor
  · intro ym
    obtain ⟨u,um,eq⟩ := List.mem_map.mp ym
    rw [finalLive,List.map_reverse,List.mem_append,List.mem_reverse] at um
    rcases um with move|fixed
    · rcases (roster_split X.steps u).mp move with c|d
      · exact List.mem_map.mpr ⟨u,List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (X.sample_roster.mem_iff.mp c)),eq⟩
      · exact False.elim (apart _ (donor u d) (eq.symm ▸ yq))
    · change u∈[X.outside,X.main.g₀,X.main.g₁] at fixed
      rcases List.mem_cons.mp fixed with rfl|h
      · exact False.elim (outside (eq.symm ▸ yq))
      · rcases List.mem_cons.mp h with z|z
        · exact List.mem_map.mpr ⟨u,List.mem_cons.mpr (.inl z),eq⟩
        · exact List.mem_map.mpr ⟨u,List.mem_cons_of_mem _
            (List.mem_cons.mpr (.inl (List.eq_of_mem_singleton z))),eq⟩
  · intro ym
    obtain ⟨u,um,eq⟩ := List.mem_map.mp ym
    exact List.mem_map.mpr ⟨u,X.centers_old um,eq⟩

/-- Start with the genuine reached large-case prefix and pay an
actual guarded star system with its outside vertex covered. The
star edges stay in the large assisted cut; the ordinary residual
row ledger can therefore use this exact payment. -/
theorem pay_large_prefix_scoped {Q W C : List (Fin w)} {E : List (Edge w)}
    (f : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E)
      (finalLive X.fixed X.steps))
    (past : DirectedSystem w) (nl : noLoops past) (a c : Fin w)
    (future : List (Fin w×Fin w)) (r : Nat)
    (state : GuardRun ((a,c)::future) past p r)
    (qa : a∈Q) (qc : c∈Q) (fa : f.image X.main.g₀=a) (fc : f.image X.main.g₁=c)
    (center : ∀ u∈X.main.centers,f.image u∈Q)
    (donor : ∀ u∈donorSites X.steps,f.image u∈W) (apart : ∀ y∈W,y∉Q)
    (out : f.image X.outside∈C) (disjoint : ∀ y∈C,y∉Q)
    (pairsND : (pairHeads ((a,c)::future)).Nodup) (pairsInside : pairHeads future⊆Q)
    (reserved : ∀ u∈X.main.centers,f.image u∉pairHeads future)
    (cool : ∀ u∈X.main.centers,outDegree past (f.image u)<p/3)
    (outCool : outDegree past (f.image X.outside)<p/3)
    (Qnd : Q.Nodup) (qlen : Q.length=p) (scale : 9*(r+future.length)≤p)
    (big : 1000000≤p) (Klarge : 3000000000≤K)
    (fresh : ∀ e∈E,e∉(cutZone Q C).edges)
    (fav :
      let score (t : Test (Fin w)) := mass X.main.centers
        (fun u => if (∀ y∈t.heads,(debitForest (Edge.graphComplete w) (orientedDebit past nl)).Adj
                          (f.image u) y) then X.main.cap u else 0)
      (((testsAt Q [] future).filter (fun t => decide (score t<3*p))).length:Rat)<
        (X.main.cap X.main.g₁:Rat)/10) :
    ∃ F : DirectedSystem w,∃ loop : noLoops F,∃ extra,
      ∃ next : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E)
        (finalLive X.fixed X.steps++extra),
        GuardRun future (past++F) p (r+1) ∧ (orientedDebit F loop).Nodup ∧
        orientedDebit F loop⊆(debitForest (cutZone Q C) (orientedDebit past nl)).edges ∧
        orientedDebit F loop⊆(cliqueZone (Q++[f.image X.outside])).edges ∧
        (orientedDebit F loop).length≤p ∧
        (∀ x∈Q,∃ e∈orientedDebit F loop,endpoint e x) ∧
        (∃ e∈orientedDebit F loop,endpoint e (f.image X.outside)) ∧
        (∀ u∈finalLive X.fixed X.steps,next.image u=f.image u) ∧
        Nonempty (PaidOriginal f F extra next) := by
  have outOld : [X.outside]⊆finalLive X.fixed X.steps :=
    fun u h => (List.eq_of_mem_singleton h).symm ▸ List.mem_append_right _ List.mem_cons_self
  have cut : (cliqueZone (Q++[f.image X.outside])).edges⊆(cutZone Q C).edges := by
    intro e h
    obtain ⟨low,high⟩ := clique_iff_onPanel.mp h
    have sub (y : Fin w) (ym : y∈Q++[f.image X.outside]) : y∈Q++C :=
      (List.mem_append.mp ym).elim (List.mem_append_left _) (fun t =>
        List.mem_append_right _ ((List.eq_of_mem_singleton t).symm ▸ out))
    apply mem_debitForest.mpr
    refine ⟨clique_iff_onPanel.mpr ⟨sub _ low,sub _ high⟩,?_⟩
    intro bad
    have c := clique_iff_onPanel.mp bad
    have lo := List.eq_of_mem_singleton ((List.mem_append.mp low).resolve_left (disjoint _ c.1))
    have hi := List.eq_of_mem_singleton ((List.mem_append.mp high).resolve_left (disjoint _ c.2))
    exact e.low_ne_high (lo.trans hi.symm)
  have smallFresh : ∀ e∈E,e∉(cliqueZone (Q++[X.outside].map f.image)).edges :=
    fun e em h => fresh e em (cut h)
  obtain ⟨F,loop,extra,next,G,nd,good,size,hit,keep,cert⟩ :=
    X.main.pay_guard_panel_original (outside:=[X.outside]) f X.centers_old (by simp) (by simp)
      outOld (fun u h => (List.eq_of_mem_singleton h).symm ▸ disjoint _ out)
      (fun u h => (List.eq_of_mem_singleton h).symm ▸ X.outsideStock.1) X.prefix_core
      past nl a c future r state qa qc fa fc center
      (X.prefix_occupied f (disjoint _ out) donor apart)
      pairsND pairsInside reserved cool (fun u h => (List.eq_of_mem_singleton h).symm ▸ outCool)
      Qnd qlen scale big Klarge smallFresh fav
  refine ⟨F,loop,extra,next,G,nd,?_,fun _ h => (mem_debitForest.mp (good h)).1,size,fun x xm => hit x (List.mem_append_left _ xm),
    hit _ (List.mem_append_right _ List.mem_cons_self),keep,cert⟩
  intro e em
  have h := mem_debitForest.mp (good em)
  exact mem_debitForest.mpr ⟨cut h.1,h.2⟩
/-- Compatibility projection; the scoped variant also tracks exactly
which outside vertex this system can mention. -/
theorem pay_large_prefix {Q W C : List (Fin w)} {E : List (Edge w)}
    (f : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E)
      (finalLive X.fixed X.steps))
    (past : DirectedSystem w) (nl : noLoops past) (a c : Fin w)
    (future : List (Fin w×Fin w)) (r : Nat)
    (state : GuardRun ((a,c)::future) past p r)
    (qa : a∈Q) (qc : c∈Q) (fa : f.image X.main.g₀=a) (fc : f.image X.main.g₁=c)
    (center : ∀ u∈X.main.centers,f.image u∈Q)
    (donor : ∀ u∈donorSites X.steps,f.image u∈W) (apart : ∀ y∈W,y∉Q)
    (out : f.image X.outside∈C) (disjoint : ∀ y∈C,y∉Q)
    (pairsND : (pairHeads ((a,c)::future)).Nodup) (pairsInside : pairHeads future⊆Q)
    (reserved : ∀ u∈X.main.centers,f.image u∉pairHeads future)
    (cool : ∀ u∈X.main.centers,outDegree past (f.image u)<p/3)
    (outCool : outDegree past (f.image X.outside)<p/3)
    (Qnd : Q.Nodup) (qlen : Q.length=p) (scale : 9*(r+future.length)≤p)
    (big : 1000000≤p) (Klarge : 3000000000≤K)
    (fresh : ∀ e∈E,e∉(cutZone Q C).edges)
    (fav :
      let score (t : Test (Fin w)) := mass X.main.centers
        (fun u => if (∀ y∈t.heads,(debitForest (Edge.graphComplete w) (orientedDebit past nl)).Adj
                          (f.image u) y) then X.main.cap u else 0)
      (((testsAt Q [] future).filter (fun t => decide (score t<3*p))).length:Rat)<
        (X.main.cap X.main.g₁:Rat)/10) :
    ∃ F : DirectedSystem w,∃ loop : noLoops F,∃ extra,
      ∃ next : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E)
        (finalLive X.fixed X.steps++extra),
        GuardRun future (past++F) p (r+1) ∧ (orientedDebit F loop).Nodup ∧
        orientedDebit F loop⊆(debitForest (cutZone Q C) (orientedDebit past nl)).edges ∧
        (orientedDebit F loop).length≤p ∧
        (∀ x∈Q,∃ e∈orientedDebit F loop,endpoint e x) ∧
        (∃ e∈orientedDebit F loop,endpoint e (f.image X.outside)) ∧
        (∀ u∈finalLive X.fixed X.steps,next.image u=f.image u) ∧
        Nonempty (PaidOriginal f F extra next) := by
  obtain ⟨F,l,extra,next,guard,nd,live,_,mass,cover,outHit,keep,orig⟩ :=
    X.pay_large_prefix_scoped f past nl a c future r state qa qc fa fc center donor apart
      out disjoint pairsND pairsInside reserved cool outCool Qnd qlen scale big Klarge fresh fav
  exact ⟨F,l,extra,next,guard,nd,live,mass,cover,outHit,keep,orig⟩

end BHPT.SmallCore.ExceptionalSelected.LargeAssistedSource
