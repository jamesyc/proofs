module
public import BHPT.SmallCoreAssistedFlexiblePay

@[expose] public section

namespace BHPT.SmallCore.Assisted
open Classical
open DiffuseOwner

namespace ClosedSource
variable {T : Tree} {q K n b : Nat} (U : ClosedSource T q K n b)

/-- Finalize one actual reached stage. Derive the whole-panel target
roster, original leaf supply, good offers, bad fallbacks and quiet
future guards from the one original source and the actual prior ledger. -/
theorem pay_closed_core_original {Q W : List (Fin w)} {E : List (Edge w)}
    (f : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) (finalLive U.fixed U.steps))
    (past : DirectedSystem w) (nl : noLoops past) (a c : Fin w)
    (future : List (Fin w×Fin w)) (r : Nat)
    (state : GuardRun ((a,c)::future) past q r)
    (qa : a∈Q) (qc : c∈Q) (fa : f.image U.g₀=a) (fc : f.image U.g₁=c)
    (hq : ∀ u∈U.centers,f.image u∈Q)
    (hw : ∀ u∈donorSites U.steps,f.image u∈W) (apart : ∀ x∈W,x∉Q)
    (pairsND : (pairHeads ((a,c)::future)).Nodup)
    (pairsInside : pairHeads future⊆Q)
    (reserved : ∀ u∈U.centers,f.image u∉pairHeads future)
    (cool : ∀ u∈U.centers,outDegree past (f.image u)<q/3)
    (Qnd : Q.Nodup) (qlen : Q.length=q) (scale : 9*(r+future.length)≤q)
    (big : 1000000≤q) (Klarge : 3000000000≤K)
    (cliqueFresh : ∀ e∈E,e∉(cliqueZone Q).edges)
    (fav :
      let score (t : Test (Fin w)) := mass U.centers
        (fun u => if (∀ y∈t.heads,(debitForest (Edge.graphComplete w) (orientedDebit past nl)).Adj
                          (f.image u) y) then U.cap u else 0)
      (((testsAt Q [] future).filter (fun t => decide (score t<3*q))).length:Rat)<
        (U.cap U.g₁:Rat)/10) :
    ∃ F : DirectedSystem w,∃ loop : noLoops F,∃ extra,
      ∃ out : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E)
              (finalLive U.fixed U.steps++extra),
        GuardRun future (past++F) q (r+1) ∧
        (orientedDebit F loop).Nodup ∧
        orientedDebit F loop⊆(debitForest (cliqueZone Q) (orientedDebit past nl)).edges ∧
        (orientedDebit F loop).length≤q ∧
        (∀ x∈Q,∃ e∈orientedDebit F loop,endpoint e x) ∧
        (∀ u∈finalLive U.fixed U.steps,out.image u=f.image u) ∧
        Nonempty (PaidOriginal f F extra out) := by
  have liveCore : finalLive U.fixed U.steps⊆T.coreLabels :=
    fun u um => (U.core_live u).mp um
  have exactOcc (y : Fin w) (ym : y∈Q) :
      y∈(finalLive U.fixed U.steps).map f.image ↔
        y∈(U.g₀::U.g₁::U.centers).map f.image := by
    constructor
    · intro h
      exact (U.occupied_literal f (fa.symm ▸ qa) (fc.symm ▸ qc) hq hw apart y).mp ⟨h,ym⟩
    · intro h
      obtain ⟨u,um,eq⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨u,U.center_bundle_live um,eq⟩
  simpa only [List.map_nil,List.append_nil] using
    U.pay_guard_panel_original (outside:=[]) f (fun _ h => U.center_bundle_live h)
      (by simp) (by simp) (by simp) (by simp) (by simp) liveCore
      past nl a c future r state qa qc fa fc hq exactOcc pairsND pairsInside reserved cool
      (by simp) Qnd qlen scale big Klarge (by simpa only [List.map_nil,List.append_nil] using cliqueFresh) fav

/-- Keep the previous physical-only API. -/
theorem pay_closed_core {Q W : List (Fin w)} {E : List (Edge w)}
    (f : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) (finalLive U.fixed U.steps))
    (past : DirectedSystem w) (nl : noLoops past) (a c : Fin w)
    (future : List (Fin w×Fin w)) (r : Nat)
    (state : GuardRun ((a,c)::future) past q r)
    (qa : a∈Q) (qc : c∈Q) (fa : f.image U.g₀=a) (fc : f.image U.g₁=c)
    (hq : ∀ u∈U.centers,f.image u∈Q)
    (hw : ∀ u∈donorSites U.steps,f.image u∈W) (apart : ∀ x∈W,x∉Q)
    (pairsND : (pairHeads ((a,c)::future)).Nodup)
    (pairsInside : pairHeads future⊆Q)
    (reserved : ∀ u∈U.centers,f.image u∉pairHeads future)
    (cool : ∀ u∈U.centers,outDegree past (f.image u)<q/3)
    (Qnd : Q.Nodup) (qlen : Q.length=q) (scale : 9*(r+future.length)≤q)
    (big : 1000000≤q) (Klarge : 3000000000≤K)
    (cliqueFresh : ∀ e∈E,e∉(cliqueZone Q).edges)
    (fav :
      let score (t : Test (Fin w)) := mass U.centers
        (fun u => if (∀ y∈t.heads,(debitForest (Edge.graphComplete w) (orientedDebit past nl)).Adj
                          (f.image u) y) then U.cap u else 0)
      (((testsAt Q [] future).filter (fun t => decide (score t<3*q))).length:Rat)<
        (U.cap U.g₁:Rat)/10) :
    ∃ F : DirectedSystem w,∃ loop : noLoops F,∃ extra,
      ∃ out : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E)
              (finalLive U.fixed U.steps++extra),
        GuardRun future (past++F) q (r+1) ∧
        (orientedDebit F loop).Nodup ∧
        orientedDebit F loop⊆(debitForest (cliqueZone Q) (orientedDebit past nl)).edges ∧
        (orientedDebit F loop).length≤q ∧
        (∀ x∈Q,∃ e∈orientedDebit F loop,endpoint e x) ∧
        ∀ u∈finalLive U.fixed U.steps,out.image u=f.image u := by
  obtain ⟨F,loop,extra,out,G,nd,live,size,hits,keep,_⟩ :=
    U.pay_closed_core_original f past nl a c future r state qa qc fa fc hq hw apart pairsND
      pairsInside reserved cool Qnd qlen scale big Klarge cliqueFresh fav
  exact ⟨F,loop,extra,out,G,nd,live,size,hits,keep⟩

end ClosedSource
end BHPT.SmallCore.Assisted
