module
public import BHPT.SmallCoreEarlyAssistedOutside
public import BHPT.SmallCoreAssistedLargeStep
public import BHPT.SmallCoreAssistedOutsideReplay

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

variable {T : Tree} {b K q z : Nat} {U : EligibleSource T n b K q}
    (X : LargeAssistedSource U p z) {Q C W : List (Fin (m+1+p))}
    {a c : Fin (m+1+p)} {future : List (Fin (m+1+p)×Fin (m+1+p))}
    {done : List (Fin (m+1+p))} {core prev : List (Edge (m+1+p))}


/-- One actual large star system uses the same original partial core and
leaf tickets as the global native EarlyRun, not a parallel witness in a
model cut.  The edge account and guard chronology advance together. -/
theorem EarlyRun.add_large_assisted_outside
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits prev)
    (L : OutsideReplay Q C p ((a,c)::future) done)
    {ignored : List (Edge (m+1+p))}
    (chron : (Z.internalDebits++prev).Perm (ignored++(core++L.physical.paid)))
    (ignoredOff : ∀ e∈ignored,¬onPanel ((Q++C)++W) e)
    (out : Fin (m+1+p)) (outC : out∈C) (outNew : out∉done)
    (ap : ∀ y∈C,y∉Q) (ha : out≠a) (hc : out≠c) (ac : a≠c)
    (qa : a∈Q) (qc : c∈Q) (outsideW : ∀ y∈W,y∉Q++C)
    (palette : ((Q++C)++W)⊆Z.outerLabels)
    (pairsND : (pairHeads ((a,c)::future)).Nodup) (pairsInside : pairHeads future⊆Q)
    (floor cLoss dLoss fLoss : Nat) (wBan extraBan : List (Fin (m+1+p)))
    (room : Assisted.Room Q W ((pairHeads ((a,c)::future)++busyForest (tailBills L.arcs) (p/3))++extraBan) wBan
      floor X.main.centers.length X.steps.length X.fixed.length cLoss dLoss fLoss)
    (positive : 0<floor) (enough : 65*p≤100*floor)
    (scale : 9*(done.length+future.length)≤p) (big : 1000000≤p) (Klarge : 3000000000≤K)
    (qlen : Q.length=p)
    (toQ : ∀ y∈W,(targetsInto core Q y).length≤cLoss)
    (toW : ∀ y∈W,(targetsInto core W y).length≤dLoss)
    (QW : ∀ y∈Q,(targetsInto core W y).length≤dLoss)
    (leftW : (targetsInto core W a).length≤fLoss) (rightW : (targetsInto core W c).length≤fLoss)
    (outW : (targetsInto core W out).length≤fLoss)
    (fresh : ∀ e∈core,e∉(cutZone Q C).edges) :
    ∃ f : PartialEmbedding T.graph (debitForest Z.hostGraph core) (finalLive X.fixed X.steps),
    ∃ F : DirectedSystem (m+1+p),∃ _loop : noLoops F,∃ extra,
    ∃ loc : PartialEmbedding T.graph (debitForest Z.hostGraph core) (finalLive X.fixed X.steps++extra),
    ∃ next : List (Edge (m+1+p)),∃ nextL : OutsideReplay Q C p future (done++[out]),
      Nonempty (Z.EarlyRun Z.hostGraph Z.internalDebits next) ∧
      nextL.arcs=L.arcs++F ∧
      (Z.internalDebits++next).Perm (ignored++((core++f.payment (fun _ => true))++nextL.physical.paid)) ∧
      (∀ u∈finalLive X.fixed X.steps,loc.image u=f.image u) ∧
      f.image X.outside=out ∧ f.image X.main.g₀=a ∧ f.image X.main.g₁=c ∧
      (∀ u∈X.main.centers,f.image u∈Q ∧ f.image u∉extraBan) ∧
      (∀ u∈donorSites X.steps,f.image u∈W ∧ f.image u∉wBan) ∧
      (∀ u∈extra, loc.image u∈Q) ∧
      Nonempty (PaidOriginal f F extra loc) := by
  obtain ⟨f,A,l,extra,loc,guards,nd,supp,scope,size,hits,outer,keep,split,ban,donor,fo,fa,fc,center,⟨paid⟩⟩ :=
    X.actual_large_step_ranged out a c outC ap ha hc ac qa qc outsideW L.arcs L.loop future done.length
      L.guard pairsND pairsInside floor cLoss dLoss fLoss wBan extraBan room positive enough scale big Klarge
      qlen (L.out_fresh out (ap _ outC) outNew) toQ toW QW leftW rightW outW fresh
  have liftQ (v : Fin (m+1+p)) (h : v∈Q) : v∈(Q++C)++W :=
    List.mem_append_left _ (List.mem_append_left _ h)
  have liftC (v : Fin (m+1+p)) (h : v∈C) : v∈(Q++C)++W :=
    List.mem_append_left _ (List.mem_append_right _ h)
  have liftW (v : Fin (m+1+p)) (h : v∈W) : v∈(Q++C)++W :=
    List.mem_append_right _ h
  have heads : ∀ u∈extra, loc.image u∈Q := by
    intro u h
    rw [paid.extraExact] at h
    obtain ⟨row,rm,eq⟩ := List.mem_map.mp h
    have arc : (f.image row.1.1,row.2)∈A := by
      rw [paid.orientation,directed]
      exact List.mem_map.mpr ⟨row,rm,rfl⟩
    have on := clique_iff_onPanel.mp (scope (paid_arc l arc))
    have head : row.2∈Q++[out] := by
      rcases Nat.lt_or_ge (f.image row.1.1).val row.2.val with h|h
      · simpa only [Edge.high,Edge.ofDistinct,dite_eq_left h] using on.2
      · simpa only [Edge.low,Edge.ofDistinct,dite_eq_right (Nat.not_lt.mpr h)] using on.1
    rw [←eq,paid.host row rm]
    rcases List.mem_append.mp head with q | bad
    · exact q
    · have xo : X.outside∈finalLive X.fixed X.steps := by
        exact List.mem_append_right _ List.mem_cons_self
      have uo : row.1.2∈extra := by rw [paid.extraExact]; exact List.mem_map.mpr ⟨row,rm,rfl⟩
      have same := loc.injectiveOn (List.mem_append_right _ uo) (List.mem_append_left _ xo)
        ((paid.host row rm).trans ((List.eq_of_mem_singleton bad).trans ((keep _ xo).trans fo).symm))
      exact False.elim ((paid.owner row rm).2.2 (same.symm ▸ xo))
  have located : ∀ u∈finalLive X.fixed X.steps++extra,loc.image u∈(Q++C)++W := by
    intro u um
    rcases List.mem_append.mp um with h|h
    · rw [keep u h]
      rcases X.main_or_donor u h with front|rest
      · rcases List.mem_append.mp front with fixed|centers
        · change u∈[X.outside,X.main.g₀,X.main.g₁] at fixed
          rcases List.mem_cons.mp fixed with rfl|t
          · exact fo.symm ▸ liftC _ outC
          · rcases List.mem_cons.mp t with rfl|t
            · exact fa.symm ▸ liftQ _ qa
            · rw [List.eq_of_mem_singleton t,fc]
              exact liftQ _ qc
        · exact liftQ _ (center u centers)
      · exact liftW _ (donor u rest).1
    · exact liftQ _ (heads _ h)
  have physical : orientedDebit A l⊆(debitForest Z.hostGraph core).edges := fun _ hm =>
    mem_debitForest.mpr ⟨Edge.mem_complete _,fun seen => fresh _ seen (mem_debitForest.mp (supp hm)).1⟩
  obtain ⟨next,legal,bill⟩ := run.add_assisted_outside Z L.loop l (L.exact ▸ chron)
    (cutZone Q C) split (L.exact ▸ L.physical.physical) supp physical nd keep paid (.outer (fun u h => palette (located u h)))
      (fun e h seen => ignoredOff e seen (loc.payment_on_panel _ _ located h))
  let nextL := L.push out future A l guards nd supp scope size hits outer
  have agree : nextL.arcs=L.arcs++A := rfl
  have same : nextL.physical.paid=orientedDebit (L.arcs++A) (noLoops_append L.loop l) :=
    nextL.exact
  exact ⟨f,A,l,extra,loc,next,nextL,legal,agree,same.symm ▸ bill,keep,fo,fa,fc,
    (fun u h => ⟨center u h,ban u h⟩),donor,heads,⟨paid⟩⟩

theorem EarlyRun.add_large_assisted
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits prev)
    (L : OutsideReplay Q C p ((a,c)::future) done)
    (chron : (Z.internalDebits++prev).Perm (core++L.physical.paid))
    (out : Fin (m+1+p)) (outC : out∈C) (outNew : out∉done)
    (ap : ∀ y∈C,y∉Q) (ha : out≠a) (hc : out≠c) (ac : a≠c)
    (qa : a∈Q) (qc : c∈Q) (outsideW : ∀ y∈W,y∉Q++C)
    (palette : ((Q++C)++W)⊆Z.outerLabels)
    (pairsND : (pairHeads ((a,c)::future)).Nodup) (pairsInside : pairHeads future⊆Q)
    (floor cLoss dLoss fLoss : Nat) (wBan extraBan : List (Fin (m+1+p)))
    (room : Assisted.Room Q W ((pairHeads ((a,c)::future)++busyForest (tailBills L.arcs) (p/3))++extraBan) wBan
      floor X.main.centers.length X.steps.length X.fixed.length cLoss dLoss fLoss)
    (positive : 0<floor) (enough : 65*p≤100*floor)
    (scale : 9*(done.length+future.length)≤p) (big : 1000000≤p) (Klarge : 3000000000≤K)
    (qlen : Q.length=p)
    (toQ : ∀ y∈W,(targetsInto core Q y).length≤cLoss)
    (toW : ∀ y∈W,(targetsInto core W y).length≤dLoss)
    (QW : ∀ y∈Q,(targetsInto core W y).length≤dLoss)
    (leftW : (targetsInto core W a).length≤fLoss) (rightW : (targetsInto core W c).length≤fLoss)
    (outW : (targetsInto core W out).length≤fLoss)
    (fresh : ∀ e∈core,e∉(cutZone Q C).edges) :
    ∃ f : PartialEmbedding T.graph (debitForest Z.hostGraph core) (finalLive X.fixed X.steps),
    ∃ F : DirectedSystem (m+1+p),∃ _loop : noLoops F,∃ extra,
    ∃ loc : PartialEmbedding T.graph (debitForest Z.hostGraph core) (finalLive X.fixed X.steps++extra),
    ∃ next : List (Edge (m+1+p)),∃ nextL : OutsideReplay Q C p future (done++[out]),
      Nonempty (Z.EarlyRun Z.hostGraph Z.internalDebits next) ∧
      nextL.arcs=L.arcs++F ∧
      (Z.internalDebits++next).Perm ((core++f.payment (fun _ => true))++nextL.physical.paid) ∧
      (∀ u∈finalLive X.fixed X.steps,loc.image u=f.image u) ∧
      f.image X.outside=out ∧ f.image X.main.g₀=a ∧ f.image X.main.g₁=c ∧
      (∀ u∈X.main.centers,f.image u∈Q ∧ f.image u∉extraBan) ∧
      (∀ u∈donorSites X.steps,f.image u∈W ∧ f.image u∉wBan) ∧
      Nonempty (PaidOriginal f F extra loc) := by
  have h := run.add_large_assisted_outside Z X L (ignored:=[])
    (by simpa only [List.nil_append] using chron) (by simp) out outC outNew ap ha hc ac qa qc
    outsideW palette pairsND pairsInside floor cLoss dLoss fLoss wBan extraBan room
    positive enough scale big Klarge qlen toQ toW QW leftW rightW outW fresh
  obtain ⟨f,F,l,extra,loc,next,L,ok,arcs,bill,keep,fo,ga,gc,center,donor,_,paid⟩ := h
  exact ⟨f,F,l,extra,loc,next,L,ok,arcs,by simpa only [List.nil_append] using bill,
    keep,fo,ga,gc,center,donor,paid⟩

end BHPT.SmallCore.Regular.Layout
