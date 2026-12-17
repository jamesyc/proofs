module
public import BHPT.SmallCoreAssistedLargeStock
public import BHPT.SmallCoreExceptionalAssistedOutsideRate

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.LargeStock
open Assisted ExceptionalSelected DiffuseOwner ExceptionalSelected.LargeAssistedSource
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {Q C W : List (Fin (m+1+p))} {b K q z : Nat} {A : Fin (m+1+p)→Tree}
  (M : Z.LargeRates Q C W b K)

/-- Exact data exported to later selected-site continuation. All
chosen original leaf indices, core labels, distinguished outside
site, and physical payment names remain the same. -/
structure JobReceipt (Q W : List (Fin (m+1+p))) (j : LargeGuest A p K n b q z) (base : List (Edge (m+1+p))) where
  core : PartialEmbedding (A j.id).graph (debitForest Z.hostGraph base)
    (finalLive j.source.fixed j.source.steps)
  arcs : DirectedSystem (m+1+p)
  extra : List (Fin (A j.id).order)
  loc : PartialEmbedding (A j.id).graph (debitForest Z.hostGraph base)
    (finalLive j.source.fixed j.source.steps++extra)
  keep : ∀ u∈finalLive j.source.fixed j.source.steps,loc.image u=core.image u
  original : PaidOriginal core arcs extra loc
  outside : core.image j.source.outside=j.id
  guardPlaced : core.image j.source.main.g₀=j.guards.1 ∧ core.image j.source.main.g₁=j.guards.2
  centerPlaced : ∀ u∈j.source.main.centers,core.image u∈Q
  donorPlaced : ∀ u∈donorSites j.source.steps,core.image u∈W
  headPlaced : ∀ u∈extra,loc.image u∈Q

variable {done : List (Fin (m+1+p))} {job : LargeGuest A p K n b q z}
  {rest : List (LargeGuest A p K n b q z)} (B : Z.LargeStock M done (job::rest))

/-- Complete large-assisted step: both physical donor bans and weight
room are computed from the literal current ledger; no permission to
choose a new center, no successful sample, and no future embedding is
postulated. Both global ledgers and every preserved degree bound advance. -/
theorem advance_outer_masked (extraW : List (Fin (m+1+p)))
    (extraRoom : 1+p/1000+M.donorCap+b+3+max (M.donorThreshold+b) M.panelCap+
      3*(max M.panelCap M.startCW)+extraW.length≤W.length)
    (small : (A job.id).coreLabels.length≤b)
    (coreSmall : (A job.id).coreGraph.edges.length≤b) :
    ∃ pay : JobReceipt Z Q W job B.core,
    ∃ next : Z.LargeStock M (done++[job.id]) rest,
      next.core=B.core++pay.core.payment (fun _ => true) ∧
      next.cut.arcs=B.cut.arcs++pay.arcs ∧ next.ignored=B.ignored ∧
      (∀ u∈finalLive job.source.fixed job.source.steps,pay.core.image u∈(Q++C)++W) ∧
      (∀ e∈pay.core.payment (fun _ => true),e.low∈W ∨ e.high∈W) ∧
      (∀ u∈finalLive job.source.fixed job.source.steps,pay.core.image u∈W→pay.core.image u∉extraW) ∧
      n*mass (pay.core.payment (fun _ => true)) (qCost C)≤100*b*p ∧
      ((busyForest (incidenceRows B.core C) (z/10000000000))⊆extraW →
        (∀ x∈W,(targetsInto B.core C x).length≤z/10000000000+1) →
        ∀ x∈W,(targetsInto next.core C x).length≤z/10000000000+1) ∧
      next.booked=B.booked++job.source.weightBill pay.core := by
  let d := C.length
  let bill := B.booked++LargeGuest.waiting (job::rest)
  let dt := done.length
  have count : dt+(job::rest).length=d := by
    have h := congrArg List.length B.stepCount
    simpa only [List.length_append,List.length_map] using h
  have totalBill : mass bill Prod.snd≤3000000*p*d := by
    unfold bill
    rw [mass_append_exact]
    have g := Nat.add_le_add B.massBook (LargeGuest.waiting_mass (job::rest))
    rwa [←Nat.add_mul,count,Nat.mul_comm] at g
  have labels : (done++job.id::rest.map LargeGuest.id).Nodup := B.stepCount.symm ▸ B.Cnd
  have now : job.id∈C := B.stepCount ▸ List.mem_append_right _ List.mem_cons_self
  have newAddr : job.id∉done := by
    intro h
    exact (List.nodup_append.mp labels).2.2 _ h _ List.mem_cons_self rfl
  have restNames : ∀ x∈rest.map LargeGuest.id,x∈C ∧ x≠job.id := by
    intro x hx
    refine ⟨B.stepCount ▸ List.mem_append_right done (List.mem_cons_of_mem _ hx),?_⟩
    exact fun hxj => (List.nodup_cons.mp (List.nodup_append.mp labels).2.1).1 (hxj ▸ hx)
  let a := job.guards.1
  let c := job.guards.2
  have nd : (a::c::pairHeads (LargeGuest.pairs rest)).Nodup := B.guardND
  have aq : a∈Q := B.pairIn List.mem_cons_self
  have cq : c∈Q := B.pairIn (List.mem_cons_of_mem _ List.mem_cons_self)
  have ac : a≠c := fun h => (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl h))
  have afterPairs : pairHeads (LargeGuest.pairs rest)⊆Q := fun _ h =>
    B.pairIn (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  let fixedLoss := max M.panelCap M.startCW
  let donorLoss := max (M.donorThreshold+b) M.panelCap
  let contact := contactBan B.core Q p
  let donor := busyForest (incidenceRows B.core W) M.donorThreshold
  let floor := (65*p+99)/100
  have parts : dt+(LargeGuest.pairs (job::rest)).length≤d := by simp only [List.length_map]; omega
  have physQ := B.charged_mass Z M
  let Rm := job.source.room_from_measured B.cut B.core bill M.qN M.wN M.qLen
    (fun y hy yq => M.outsideW y hy (List.mem_append_left _ yq))
    d donorLoss fixedLoss parts M.groups M.big M.bigK small totalBill physQ (by
      have h := M.Wroom
      change _≤W.length
      omega)
  have contacts : contact.length≤p/1000 := by
    have assumed := donor_busy_true B.core Q (p/1000000)
    change (p/1000000)*contact.length≤mass B.core (qCost Q) at assumed
    have first := Nat.le_trans (Nat.mul_le_mul_left 2000000000 assumed) physQ
    have paper : 2000000000*((p/1000000)*contact.length)=
        (2000000*(p/1000000))*(1000*contact.length) := by
      conv => lhs; rw [show (2000000000 : Nat)=1000*2000000 by decide]
      ac_rfl
    rw [paper] at first
    have le : p≤2000000*(p/1000000) := by have h := M.big; omega
    have less := Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.mul_le_mul_right _ le) first)
      (show 0<p by have h := M.big; omega)
    omega
  have asked : 1+contact.length+(donor++extraW).length+job.source.steps.length+job.source.fixed.length+
      donorLoss+job.source.fixed.length*fixedLoss≤W.length := by
    have h := B.donor_ban_count Z M
    change donor.length≤M.donorCap at h
    have hc := job.source.prefix_count small
    change 1+contact.length+(donor++extraW).length+job.source.steps.length+3+donorLoss+
      3*fixedLoss≤W.length
    rw [List.length_append]
    change 1+p/1000+M.donorCap+b+3+donorLoss+3*fixedLoss+extraW.length≤W.length at extraRoom
    omega
  let room := Rm.extra_donor_ban asked
  have big := M.big
  have size := M.groups
  have bnd := M.bigK
  have freshOut := M.sep _ now
  obtain ⟨f,S,loop,extra,loc,next,N,⟨native⟩,arcEq,names,keep,fo,fa,fc,center,donors,heads,⟨pay⟩⟩ :=
    B.old.add_large_assisted_outside Z job.source B.cut B.named B.ignoredOff job.id now newAddr M.sep
      (fun h => freshOut (h.symm ▸ aq)) (fun h => freshOut (h.symm ▸ cq)) ac aq cq M.outsideW M.palette
      nd afterPairs floor (2*(p/1000000)) donorLoss fixedLoss (contact++(donor++extraW)) (weightedBan bill p) room
      (by change 0<(65*p+99)/100; omega) (by change 65*p≤100*((65*p+99)/100); omega)
      (by change 9*(dt+(LargeGuest.pairs rest).length)≤p; simp only [List.length_map]; change dt+(job::rest).length=C.length at count; simp only [List.length_cons] at count; omega)
      (by omega) (by omega) M.qLen B.contact
      (fun y hy => Nat.le_trans (B.donor y hy) (Nat.le_max_left _ _))
      (fun y hy => Nat.le_trans (B.charged_panel Z M y hy) (Nat.le_max_right _ _))
      (Nat.le_trans (B.charged_panel Z M a aq) (Nat.le_max_left _ _))
      (Nat.le_trans (B.charged_panel Z M c cq) (Nat.le_max_left _ _))
      (Nat.le_trans (B.unopened _ List.mem_cons_self) (Nat.le_max_right _ _)) B.off
  let new := f.payment (fun _ => true)
  let Wgt := job.source.weightBill f
  have WQ (y : Fin (m+1+p)) (h : y∈W) : y∉Q := fun t =>
    M.outsideW y h (List.mem_append_left _ t)
  have centerQ (u : Fin (A job.id).order) (um : u∈job.source.main.centers) : f.image u∈Q :=
    (center u um).1
  have donorW (u : Fin (A job.id).order) (um : u∈donorSites job.source.steps) : f.image u∈W :=
    (donors u um).1
  have centerGood (u : Fin (A job.id).order) (um : u∈job.source.main.centers) :
      forestLoad bill (f.image u)<10^10*p := by
    apply Nat.lt_of_not_ge
    intro high
    exact (center u um).2 (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true high⟩)
  have newMass := job.source.debit_panel_mass f M.qN (fo.symm ▸ freshOut)
    (fa.symm ▸ aq) (fc.symm ▸ cq) centerQ donorW WQ
  have both := job.source.double_donor_cap B.core f (fo.symm ▸ now) M.sep (fa.symm ▸ aq) (fc.symm ▸ cq)
    centerQ M.donorThreshold (fun u h => ⟨(donors u h).1,fun hm => (donors u h).2
      (List.mem_append.mpr ((List.mem_append.mp hm).elim Or.inl
        (fun hd => Or.inr (List.mem_append_left _ hd))))⟩)
    M.outsideW B.contact B.donor small M.bigK
  have newLen : new.length≤b := by
    rw [show new=f.payment (fun _ => true) from rfl,PartialEmbedding.payment_length]
    have sub : ((A job.id).graph.induce (finalLive job.source.fixed job.source.steps)).edges⊆
        (A job.id).coreGraph.edges := by
      intro e h
      have m := List.mem_filter.mp h
      have ends := Bool.and_eq_true_iff.mp m.2
      exact List.mem_filter.mpr ⟨m.1,Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true (job.source.prefix_live_core _ (of_decide_eq_true ends.1)),
          decide_eq_true (job.source.prefix_live_core _ (of_decide_eq_true ends.2))⟩⟩
    exact Nat.le_trans (List.length_filter_le _ _)
      (Nat.le_trans (List.Nodup.length_le_of_subset
          ((A job.id).graph.induce (finalLive job.source.fixed job.source.steps)).nodup sub) coreSmall)
  let state : Z.LargeStock M (done++[job.id]) rest := {
    prev := next
    core := B.core++new
    ignored := B.ignored
    ignoredOff := B.ignoredOff
    old := native
    cut := N
    named := names
    off := fun e em => (List.mem_append.mp em).elim (B.off e)
      (job.source.prefix_core_disjoint f Q C W donorW M.outsideW e)
    booked := B.booked++Wgt
    stepCount := by simpa only [List.append_assoc,List.singleton_append,List.map_cons] using B.stepCount
    Cnd := B.Cnd
    guardND := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
    pairIn := afterPairs
    massBook := by
      rw [mass_append_exact,List.length_append,List.length_singleton,Nat.succ_mul]
      exact Nat.add_le_add B.massBook (job.source.weight_bill_mass f)
    peakBook := job.replace_guard_book f fa fc B.booked rest B.peakBook centerGood
    edgeCount := by
      rw [List.length_append,List.length_append,List.length_singleton,Nat.succ_mul]
      have h := B.edgeCount
      omega
    massContact := by
      rw [mass_append_exact,Nat.mul_add,List.length_append,List.length_singleton,Nat.succ_mul]
      exact Nat.le_trans (Nat.add_le_add B.massContact newMass) (by omega)
    panel := by
      intro x h
      rw [target_into_append,List.length_append,Nat.mul_add]
      change _≤n*M.startQW+100*b*mass (B.booked++Wgt) _
      rw [mass_append_exact,Nat.mul_add]
      have cost := job.source.debit_panel_site f (fo.symm ▸ freshOut) (fa.symm ▸ aq) (fc.symm ▸ cq)
        centerQ donorW WQ x h
      have wpt := Nat.add_le_add (B.panel x h) cost
      change _≤n*M.startQW+100*b*mass B.booked _+100*b*mass Wgt _ at wpt
      exact Nat.le_trans wpt (by omega)
    donor := both.2
    contact := both.1
    unopened := by
      intro x h
      have pair := restNames x h
      have untouched := job.source.foreign_outside_untouched f job.id x fo pair.2 pair.1
        M.sep M.outsideW (fa.symm ▸ aq) (fc.symm ▸ cq) centerQ donorW
      have r := B.unopened x (List.mem_cons_of_mem _ h)
      rw [target_into_append,List.length_append]
      change (targetsInto B.core W x).length+((debitTargets new x).filter _).length≤_
      change debitTargets new x=[] at untouched
      simpa [untouched] using r
  }
  have scope (u) (hm : u∈finalLive job.source.fixed job.source.steps) : f.image u∈(Q++C)++W := by
    rcases job.source.main_or_donor u hm with front|tail
    · apply List.mem_append_left
      rcases List.mem_append.mp front with fixed|centers
      · change u∈[job.source.outside,job.source.main.g₀,job.source.main.g₁] at fixed
        rcases List.mem_cons.mp fixed with rfl|fixed
        · exact List.mem_append_right _ (fo.symm ▸ now)
        · apply List.mem_append_left
          rcases List.mem_cons.mp fixed with rfl|fixed
          · exact fa.symm ▸ aq
          · exact (List.eq_of_mem_singleton fixed).symm ▸ (fc.symm ▸ cq)
      · exact List.mem_append_left _ (centerQ _ centers)
    · exact List.mem_append_right _ (donorW _ tail)
  have touch (e) (em : e∈f.payment (fun _ => true)) : e.low∈W ∨ e.high∈W := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp em
    have src := PartialEmbedding.mem_ownedSource.mp a.property
    rcases job.source.main_or_donor _ src.2.1 with l|l
    · rcases job.source.main_or_donor _ src.2.2.1 with r|r
      · exact False.elim (job.source.main_pool_independent _ _ l r ⟨a.val,src.1,.inl ⟨rfl,rfl⟩⟩)
      · exact (f.transport_ends a).elim (fun ⟨_,h⟩ => .inr (h ▸ donorW _ r))
          (fun ⟨_,h⟩ => .inl (h ▸ donorW _ r))
    · exact (f.transport_ends a).elim (fun ⟨h,_⟩ => .inl (h ▸ donorW _ l))
        (fun ⟨h,_⟩ => .inr (h ▸ donorW _ l))
  have guarded (u) (um : u∈finalLive job.source.fixed job.source.steps)
      (uw : f.image u∈W) (bad : f.image u∈extraW) : False := by
    rcases job.source.main_or_donor u um with main|don
    · rcases List.mem_append.mp main with fixed|ctr
      · change u∈[job.source.outside,job.source.main.g₀,job.source.main.g₁] at fixed
        rcases List.mem_cons.mp fixed with out|guards
        · rw [out,fo] at uw
          exact M.outsideW _ uw (List.mem_append_right _ now)
        rcases List.mem_cons.mp guards with ga|gc
        · rw [ga,fa] at uw
          exact WQ _ uw aq
        rw [List.mem_singleton.mp gc,fc] at uw
        exact WQ _ uw cq
      · exact WQ _ uw (centerQ u ctr)
    exact (donors u don).2 (List.mem_append_right _ (List.mem_append_right _ bad))
  refine ⟨⟨f,S,extra,loc,keep,pay,fo,⟨fa,fc⟩,centerQ,donorW,heads⟩,state,rfl,arcEq,rfl,scope,touch,?_,?_,?_,rfl⟩
  · exact guarded
  · exact job.source.assisted_C_payment_mass f B.Cnd M.sep M.outsideW
      (fa.symm ▸ aq) (fc.symm ▸ cq) centerQ donorW
  · intro includes old
    exact job.source.assisted_C_guard B.core f M.sep M.outsideW
      (fa.symm ▸ aq) (fc.symm ▸ cq) centerQ donorW
      (fun u um uw h => guarded u um uw (includes h)) old

theorem advance_masked (extraW : List (Fin (m+1+p)))
    (extraRoom : 1+p/1000+M.donorCap+b+3+max (M.donorThreshold+b) M.panelCap+
      3*(max M.panelCap M.startCW)+extraW.length≤W.length)
    (small : (A job.id).coreLabels.length≤b)
    (coreSmall : (A job.id).coreGraph.edges.length≤b) :
    ∃ pay : JobReceipt Z Q W job B.core,
    ∃ next : Z.LargeStock M (done++[job.id]) rest,
      next.core=B.core++pay.core.payment (fun _ => true) ∧
      next.cut.arcs=B.cut.arcs++pay.arcs ∧ next.ignored=B.ignored ∧
      (∀ u∈finalLive job.source.fixed job.source.steps,pay.core.image u∈(Q++C)++W) ∧
      (∀ e∈pay.core.payment (fun _ => true),e.low∈W ∨ e.high∈W) ∧
      (∀ u∈finalLive job.source.fixed job.source.steps,pay.core.image u∈W→pay.core.image u∉extraW) ∧
      next.booked=B.booked++job.source.weightBill pay.core := by
  obtain ⟨pay,next,c,a,k,l,t,avoid,_,_,bill⟩ := B.advance_outer_masked Z M extraW extraRoom small coreSmall
  exact ⟨pay,next,c,a,k,l,t,avoid,bill⟩

theorem advance_scoped (small : (A job.id).coreLabels.length≤b)
    (coreSmall : (A job.id).coreGraph.edges.length≤b) :
    ∃ pay : JobReceipt Z Q W job B.core,
    ∃ next : Z.LargeStock M (done++[job.id]) rest,
      next.core=B.core++pay.core.payment (fun _ => true) ∧
      next.cut.arcs=B.cut.arcs++pay.arcs ∧ next.ignored=B.ignored ∧
      (∀ u∈finalLive job.source.fixed job.source.steps,pay.core.image u∈(Q++C)++W) ∧
      (∀ e∈pay.core.payment (fun _ => true),e.low∈W ∨ e.high∈W) ∧
      next.booked=B.booked++job.source.weightBill pay.core := by
  obtain ⟨pay,next,core,arcs,old,loc,touch,_,bill⟩ := B.advance_masked Z M []
    (by simpa only [List.length_nil,Nat.add_zero] using M.Wroom) small coreSmall
  exact ⟨pay,next,core,arcs,old,loc,touch,bill⟩

theorem advance (small : (A job.id).coreLabels.length≤b)
    (coreSmall : (A job.id).coreGraph.edges.length≤b) :
    ∃ pay : JobReceipt Z Q W job B.core,
    ∃ next : Z.LargeStock M (done++[job.id]) rest,
      next.core=B.core++pay.core.payment (fun _ => true) ∧
      next.cut.arcs=B.cut.arcs++pay.arcs ∧ next.booked=B.booked++job.source.weightBill pay.core := by
  obtain ⟨pay,next,cuts,arcs,_,_,_,bill⟩ := B.advance_scoped Z M small coreSmall
  exact ⟨pay,next,cuts,arcs,bill⟩

end BHPT.SmallCore.Regular.Layout.LargeStock
