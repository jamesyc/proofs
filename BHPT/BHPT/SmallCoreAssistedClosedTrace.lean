module
public import BHPT.SmallCoreAssistedClosedMoves

@[expose] public section

namespace BHPT.SmallCore.Assisted.ClosedSource
open DiffuseOwner
open Classical

variable {T : Tree} {q K n b : Nat} (U : ClosedSource T q K n b)

abbrev cap (_U : ClosedSource T q K n b) (u : Fin T.order) := effective q (tipCount T u)

theorem core_live : ∀ u,u∈finalLive U.fixed U.steps ↔ u∈T.coreLabels := by
  intro u
  simpa only [finalLive,List.map_reverse,List.mem_append,List.mem_reverse] using U.live_core u

private theorem raw_fee
    {future : List (Fin w×Fin w)} {past : DirectedSystem w}
    (ok : GuardRun future past q r) (no : noLoops past)
    (floor : Nat) (large : 100≤q) (scale : 9*r≤q) (enough : 65*q≤100*floor)
    (Q : List (Fin w)) :
    ∀ t∈testsAt Q [] future,
      10*(incompat (orientedDebit past no) t).length≤9*floor := by
  have M := guard_physical_degrees ok no
  intro t mt
  rcases List.mem_append.mp mt with m|m
  · obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
    apply single_probe_budget _ _ q floor large enough
    have le := M.1 y
    omega
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
    exact pair_probe_budget _ _ _ q floor r large enough scale (M.2 a ha).1 (M.2 a ha).2

/-- Select a reachable actual core embedding with all original donor
and forbidden-label receipts, and fewer than L/10 bad fixed tests.
The test population is fixed before the core draws; it is not
conditioned on the final subset occupied by this guest. -/
theorem favorable_guard_core {E : List (Edge w)} {Q W qBan wBan : List (Fin w)}
    {fixed : List (Fin T.order)} {steps : List (CoreMove T.order)}
    (initial : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) fixed)
    (R : CoreRun T (debitForest (Edge.graphComplete w) E) fixed initial steps)
    (roster : (sampled steps).Perm U.centers)
    (floor : Nat) (stock : R.localStock Q floor) (book : R.addresses Q W qBan wBan)
    (qlen : Q.length=q) (qND : Q.Nodup)
    {future : List (Fin w×Fin w)} {past : DirectedSystem w} {r : Nat}
    (state : GuardRun future past q r) (nl : noLoops past)
    (pairsND : (pairHeads future).Nodup) (pairsInside : pairHeads future⊆Q)
    (big : 100≤q) (scale : 9*r≤q) (enough : 65*q≤100*floor) :
    ∃ f : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) (finalLive fixed steps),
      (∀ u∈fixed,f.image u=initial.image u) ∧
      (∀ u∈U.centers,f.image u∈Q ∧ f.image u∉qBan) ∧
      (∀ u∈donorSites steps,f.image u∈W ∧ f.image u∉wBan) ∧
      let score (t : Test (Fin w)) := mass U.centers
        (fun u => if (∀ y∈t.heads,(debitForest (Edge.graphComplete w) (orientedDebit past nl)).Adj
                          (f.image u) y) then U.cap u else 0)
      (((testsAt Q [] future).filter (fun t => decide (score t<3*q))).length:Rat)<
        (U.cap U.g₁:Rat)/10 := by
  let B := Edge.graphComplete w
  let old := orientedDebit past nl
  let tests := testsAt Q [] future
  have sub : sampled steps ⊆ U.centers := fun _ hm => roster.mem_iff.mp hm
  have sameMass (weight : Fin T.order→Nat) : mass (sampled steps) weight=mass U.centers weight :=
    (roster.map weight).sum_nat
  have large : 0<U.cap U.g₁ := Nat.lt_of_lt_of_le (by decide) U.cap2
  have weightTop : ∀ u∈sampled steps,U.cap u≤U.cap U.g₁ := fun u hu => U.prefer u (sub hu)
  have allMass : 1000*q≤((sampled steps).map U.cap).sum := by
    change 1000*q≤mass (sampled steps) U.cap
    rw [sameMass]
    exact U.enough
  have cnt : tests.length≤q := qlen ▸ tests_number (occupied:=[]) qND pairsND pairsInside
  have inside (t : Test (Fin w)) (ht : t∈tests) : t.heads⊆Q :=
    fun _ h => tests_heads_sub pairsInside (List.mem_flatMap.mpr ⟨t,ht,h⟩)
  have fee := raw_fee state nl floor big scale enough Q
  obtain ⟨g,tr,reached,read,good⟩ := R.favorable tests U.cap (U.cap U.g₁) q floor
    large (R.stock_of_local Q floor stock) weightTop allMass cnt
    (B:=B) (E:=old) (fun _ _ _ _ ne => Graph.adj_complete.mpr ne) inside fee
  obtain ⟨f,kept,fread,centers,donors⟩ := R.place_addresses tr reached Q W qBan wBan book
  have onCenters := List.map_inj_left.mp (read.trans fread.symm)
  have scoreEq (t : Test (Fin w)) :
      mass (sampled steps) (fun u =>
        if ∀ y∈t.heads,(debitForest B old).Adj (g.image u) y then U.cap u else 0) =
      mass U.centers (fun u =>
        if ∀ y∈t.heads,(debitForest B old).Adj (f.image u) y then U.cap u else 0) := by
    rw [←sameMass]
    unfold mass
    congr 1
    exact List.map_congr_left (fun u hu => by rw [onCenters u hu])
  refine ⟨f,kept,fun u h => centers u (roster.mem_iff.mpr h),donors,?_⟩
  dsimp at good ⊢
  rw [show List.filter (fun t => decide (mass U.centers (fun u =>
    if ∀ y∈t.heads,(debitForest B old).Adj (f.image u) y then U.cap u else 0)<3*q)) tests =
    List.filter (fun t => decide (mass (sampled steps) (fun u =>
    if ∀ y∈t.heads,(debitForest B old).Adj (g.image u) y then U.cap u else 0)<3*q)) tests from ?_]
  · exact good
  · exact List.filter_congr (fun t _ => by rw [scoreEq t])
/-- Original two-guard specialization of the shared real test law. -/
theorem favorable_closed_core {E : List (Edge w)} {Q W qBan wBan : List (Fin w)}
    {a c : Fin w} {apart : a≠c}
    (R : CoreRun T (debitForest (Edge.graphComplete w) E) U.fixed
      (U.seedGuards _ a c apart) U.steps)
    (floor : Nat) (stock : R.localStock Q floor) (book : R.addresses Q W qBan wBan)
    (qlen : Q.length=q) (qND : Q.Nodup)
    {future : List (Fin w×Fin w)} {past : DirectedSystem w} {r : Nat}
    (state : GuardRun future past q r) (nl : noLoops past)
    (pairsND : (pairHeads future).Nodup) (pairsInside : pairHeads future⊆Q)
    (big : 100≤q) (scale : 9*r≤q) (enough : 65*q≤100*floor) :
    ∃ f : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E)
          (finalLive U.fixed U.steps),
      f.image U.g₀=a ∧ f.image U.g₁=c ∧
      (∀ u∈U.centers,f.image u∈Q ∧ f.image u∉qBan) ∧
      (∀ u∈donorSites U.steps,f.image u∈W ∧ f.image u∉wBan) ∧
      let score (t : Test (Fin w)) := mass U.centers
        (fun u => if (∀ y∈t.heads,(debitForest (Edge.graphComplete w) (orientedDebit past nl)).Adj
                          (f.image u) y) then U.cap u else 0)
      (((testsAt Q [] future).filter (fun t => decide (score t<3*q))).length:Rat)<
        (U.cap U.g₁:Rat)/10 := by
  obtain ⟨f,kept,center,donor,score⟩ := U.favorable_guard_core
    (U.seedGuards _ a c apart) R U.steps_center_list floor stock book
    qlen qND state nl pairsND pairsInside big scale enough
  exact ⟨f,(kept _ List.mem_cons_self).trans (U.seed_left _ _ _ _),
    (kept _ (List.mem_cons_of_mem _ List.mem_cons_self)).trans (U.seed_right _ _ _ _),
    center,donor,score⟩

end BHPT.SmallCore.Assisted.ClosedSource
