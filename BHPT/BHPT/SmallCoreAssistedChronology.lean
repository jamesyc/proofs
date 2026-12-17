module
public import BHPT.SmallCoreAssistedChronologyStep
public import BHPT.SmallCoreAssistedAddresses

@[expose] public section

namespace BHPT.SmallCore.Assisted

variable {T : Tree} {w : Nat} {E : List (Edge w)} {fixed : List (Fin T.order)}
variable {Q W qBan wBan : List (Fin w)} {floor oc core cLoss dLoss fLoss : Nat}
variable (N : Room Q W qBan wBan floor oc core fixed.length cLoss dLoss fLoss)
variable (marker : Fin T.order→Bool) (root : Fin T.order)
variable (seed : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) fixed)

structure ChronologyPrefix (done pending : List (CoreMove T.order))
    (P : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) (done.map Prod.fst++fixed)) : Prop where
  nd : (done.map Prod.fst++fixed++pending.map Prod.fst).Nodup
  withinCore : done.length+pending.length≤core
  withinQ : (sampled done).length+(sampled pending).length≤oc
  ordered : (pending.map Prod.fst).Pairwise (fun u v => T.graph.depth root u≤T.graph.depth root v)
  prior : ∀ u∈done.map Prod.fst,∀ v∈pending.map Prod.fst,
    T.graph.depth root u≤T.graph.depth root v
  markD : ∀ a∈done,a.2=marker a.1
  markP : ∀ a∈pending,a.2=marker a.1
  cImage : ∀ u∈sampled done,P.image u∈Q
  dImage : ∀ u∈donorSites done,P.image u∈W
  keepFixed : ∀ u∈fixed,P.image u=seed.image u

theorem prefix_extend {done pending : List (CoreMove T.order)}
    {P : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) (done.map Prod.fst++fixed)}
    {x : Fin T.order} {tag : Bool} (a : Fin w)
    (S : ChronologyPrefix (oc:=oc) (core:=core) (Q:=Q) (W:=W)
      marker root seed done ((x,tag)::pending) P)
    (new : x∉done.map Prod.fst++fixed) (fresh : a∉(done.map Prod.fst++fixed).map P.image)
    (edge : ∀ y∈done.map Prod.fst++fixed,T.graph.Adj x y→(debitForest (Edge.graphComplete w) E).Adj a (P.image y))
    (img : if tag then a∈Q else a∈W) :
    ChronologyPrefix (oc:=oc) (core:=core) (Q:=Q) (W:=W) marker root seed
      ((x,tag)::done) pending (P.grow x a new fresh edge) := by
  let G := P.grow x a new fresh edge
  have atX : G.image x=a := P.grow_self new fresh edge
  have back (u : Fin T.order) (um : u∈done.map Prod.fst++fixed) :
      G.image u=P.image u := P.grow_old new fresh edge um
  let K := done.map Prod.fst++fixed
  have oldN : (K++x::pending.map Prod.fst).Nodup := S.nd
  have perm : (x::K++pending.map Prod.fst).Perm (K++x::pending.map Prod.fst) :=
    by simpa [List.append_assoc] using
      (List.perm_append_comm (l₁:=[x]) (l₂:=K)).append_right (pending.map Prod.fst)
  refine ⟨perm.nodup_iff.mpr oldN,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have h := S.withinCore
    simp only [List.length_cons] at *
    omega
  · have h := S.withinQ
    cases tag <;> simp [sampled] at * <;> omega
  · exact (List.pairwise_cons.mp S.ordered).2
  · intro u um v vm
    rcases List.mem_cons.mp um with e|um
    · subst u
      exact (List.pairwise_cons.mp S.ordered).1 v vm
    · exact S.prior u um v (List.mem_cons_of_mem _ vm)
  · intro r rm
    rcases List.mem_cons.mp rm with e|rm
    · subst r
      exact S.markP _ List.mem_cons_self
    · exact S.markD r rm
  · exact fun r rm => S.markP r (List.mem_cons_of_mem _ rm)
  · intro u um
    cases tag with
    | false =>
      change u∈sampled done at um
      rw [back _ (List.mem_append_left _ ((roster_split done u).mpr (.inl um)))]
      exact S.cImage u um
    | true =>
      change u∈x::sampled done at um
      rcases List.mem_cons.mp um with e|h
      · subst u
        rw [atX]
        exact img
      · rw [back _ (List.mem_append_left _ ((roster_split done u).mpr (.inl h)))]
        exact S.cImage u h
  · intro u um
    cases tag with
    | false =>
      change u∈x::donorSites done at um
      rcases List.mem_cons.mp um with e|h
      · subst u
        rw [atX]
        exact img
      · rw [back _ (List.mem_append_left _ ((roster_split done u).mpr (.inr h)))]
        exact S.dImage u h
    | true =>
      change u∈donorSites done at um
      rw [back _ (List.mem_append_left _ ((roster_split done u).mpr (.inr um)))]
      exact S.dImage u um
  · intro u um
    exact (back _ (List.mem_append_right _ um)).trans (S.keepFixed u um)

namespace CoreRun

/-- The law offers the entire current center palette. This is stronger
than a floor certificate and lets deterministic callers choose the
actual minimum-load eligible label, not a minimum of a subpanel. -/
def exactCenters {A : Graph w} (Q qBan : List (Fin w)) :
    {L : List (Fin T.order)} → {P : PartialEmbedding T.graph A L} →
    {steps : List (CoreMove T.order)} → CoreRun T A L P steps → Prop
  | _, _, _, .finish => True
  | _, _, _, .donor _ _ _ _ _ rest => exactCenters Q qBan rest
  | _, P, _, .center x choices _ _ _ _ rest =>
    choices=centerChoices P x Q qBan ∧ ∀ a,exactCenters Q qBan (rest a)

end CoreRun

omit N in
/-- Continue a native run with already embedded donor parents and
already occupied center addresses. The prefix carries its original
ordering, palette and exact embedded names. -/
theorem resume_actual_visible_run {vis : Nat}
    (V : VisibleRoom Q W qBan wBan floor oc core fixed.length cLoss dLoss fLoss vis)
    (done pending : List (CoreMove T.order))
    (P : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) (done.map Prod.fst++fixed))
    (start : ChronologyPrefix (oc:=oc) (core:=core) (Q:=Q) (W:=W) marker root seed done pending P)
    (floor0 : 0<floor)
    (centerNoGuard : ∀ x,marker x=true→∀ u∈fixed,¬T.graph.Adj x u)
    (centerIndependent : ∀ x,marker x=true→∀ u,marker u=true→¬T.graph.Adj x u)
    (qRate : ∀ y∈W,(targetsInto E Q y).length≤cLoss)
    (dRate : ∀ y∈W,(targetsInto E W y).length≤dLoss)
    (cRate : ∀ y∈Q,(targetsInto E W y).length≤dLoss)
    (fixedRate : ∀ u∈fixed,(targetsInto E W (seed.image u)).length≤fLoss)
    (visible : ∀ x∈pending.map Prod.fst,(visibleNeighbors (T:=T) (old:=fixed) x).length≤vis) :
    ∃ R : CoreRun T (debitForest (Edge.graphComplete w) E) (done.map Prod.fst++fixed) P pending,
      R.localStock Q floor ∧ R.addresses Q W qBan wBan ∧ R.exactCenters Q qBan := by
  have go (pending : List (CoreMove T.order)) :
      ∀ done (P : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E)
          (done.map Prod.fst++fixed)),
        (∀ x∈pending.map Prod.fst,(visibleNeighbors (T:=T) (old:=fixed) x).length≤vis) →
        ChronologyPrefix (oc:=oc) (core:=core) (Q:=Q) (W:=W) marker root seed done pending P →
        ∃ R : CoreRun T _ _ P pending,R.localStock Q floor ∧ R.addresses Q W qBan wBan ∧ R.exactCenters Q qBan := by
    induction pending with
    | nil => exact fun _ _ _ _ => ⟨.finish,trivial,trivial,trivial⟩
    | cons move tail ih =>
      rcases move with ⟨x,tag⟩
      intro done P seen S
      have tailSeen : ∀ u∈tail.map Prod.fst,(visibleNeighbors (T:=T) (old:=fixed) u).length≤vis :=
        fun u h => seen u (List.mem_cons_of_mem _ h)
      have new : x∉done.map Prod.fst++fixed := by
        have p := List.nodup_append.mp (show
          ((done.map Prod.fst++fixed)++x::tail.map Prod.fst).Nodup from S.nd)
        exact fun h => p.2.2 x h x List.mem_cons_self rfl
      have prior : AtStep (oc:=oc) (core:=core) (gc:=fixed.length) (cLoss:=cLoss) (dLoss:=dLoss)
          (fLoss:=fLoss) (Q:=Q) (W:=W) done fixed P marker x root := {
        doneND := (List.nodup_append.mp (List.nodup_append.mp S.nd).1).1
        before := fun y ym => S.prior y ym x List.mem_cons_self
        markerTrue := by
          intro u um
          obtain ⟨r,rm,e⟩ := List.mem_map.mp um
          have a := List.mem_filter.mp rm
          exact e ▸ (S.markD r a.1).symm.trans a.2
        center := S.cImage
        donor := S.dImage
        cCount := Nat.le_trans (Nat.le_add_right _ _) S.withinQ
        dCount := Nat.le_trans (Nat.le_add_right _ _) S.withinCore
        fCount := rfl
        toQ := qRate
        toW₀ := dRate
        toW₁ := cRate
        guardW := fun u um => (S.keepFixed u um).symm ▸ fixedRate u um
        fixedApart := centerNoGuard x
        centerApart := centerIndependent x
      }
      cases tag with
      | false =>
        let R := centerChoices P x W wBan
        have size := actual_donor_visible_room V prior (seen x List.mem_cons_self)
        have non : R≠[] := fun e => by change 1≤R.length at size; simp [e] at size
        obtain ⟨a,am⟩ := List.exists_mem_of_ne_nil R non
        have adm := mem_forestChoices.mp am
        have loc := mem_maskForest.mp adm.1
        obtain ⟨next,same⟩ := ih ((x,false)::done) (P.grow x a new adm.2.1 adm.2.2) tailSeen
          (prefix_extend marker root seed a S new adm.2.1 adm.2.2 loc.1)
        exact ⟨.donor x a new adm.2.1 adm.2.2 next,same.1,⟨loc,same.2.1⟩,same.2.2⟩
      | true =>
        let R := centerChoices P x Q qBan
        have htag : marker x=true := (S.markP (x,true) List.mem_cons_self).symm
        have size := actual_center_visible_room V prior htag
        have rpos : 0<R.length := Nat.lt_of_lt_of_le floor0 size
        have nd : R.Nodup := forestChoices_nodup P x (maskForest_nodup V.qNodup)
        have loc (a : {a // a∈R}) : a.val∈Q := center_choices_sub P x Q qBan a.property
        let adm (a : {a // a∈R}) := (mem_forestChoices.mp a.property).2
        have follow (a : {a // a∈R}) := ih ((x,true)::done)
          (P.grow x a.val new (adm a).1 (adm a).2) tailSeen
          (prefix_extend marker root seed a.val S new (adm a).1 (adm a).2 (loc a))
        classical
        let next (a : {a // a∈R}) := Classical.choose (follow a)
        exact ⟨.center x R new rpos nd adm next,
          ⟨size,center_choices_sub P x Q qBan,fun a => (Classical.choose_spec (follow a)).1⟩,
          ⟨(fun _ hm => (mem_forestChoices.mp hm).1),fun a => (Classical.choose_spec (follow a)).2.1⟩,
          rfl,fun a => (Classical.choose_spec (follow a)).2.2⟩
  exact go pending done P visible start

include N

theorem resume_actual_run (done pending : List (CoreMove T.order))
    (P : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) (done.map Prod.fst++fixed))
    (start : ChronologyPrefix (oc:=oc) (core:=core) (Q:=Q) (W:=W) marker root seed done pending P)
    (floor0 : 0<floor)
    (centerNoGuard : ∀ x,marker x=true→∀ u∈fixed,¬T.graph.Adj x u)
    (centerIndependent : ∀ x,marker x=true→∀ u,marker u=true→¬T.graph.Adj x u)
    (qRate : ∀ y∈W,(targetsInto E Q y).length≤cLoss)
    (dRate : ∀ y∈W,(targetsInto E W y).length≤dLoss)
    (cRate : ∀ y∈Q,(targetsInto E W y).length≤dLoss)
    (fixedRate : ∀ u∈fixed,(targetsInto E W (seed.image u)).length≤fLoss) :
    ∃ R : CoreRun T (debitForest (Edge.graphComplete w) E) (done.map Prod.fst++fixed) P pending,
      R.localStock Q floor ∧ R.addresses Q W qBan wBan ∧ R.exactCenters Q qBan :=
  resume_actual_visible_run marker root seed N.visible done pending P start floor0 centerNoGuard
    centerIndependent qRate dRate cRate fixedRate (fun _ _ => List.length_filter_le _ _)

/-- Compile an actual chronology for one guest from its rooted source
order and the native debit history. No prechosen center map is assumed.
For the duration of one guest prefix, weighted busy masks stay fixed:
new payments at a site of this guest cannot charge a second insertion
at that same host because physical injectivity is imposed every step. -/
theorem build_actual_run (steps : List (CoreMove T.order))
    (tags : ∀ a∈steps,a.2=marker a.1)
    (ids : (fixed++steps.map Prod.fst).Nodup)
    (ordered : (steps.map Prod.fst).Pairwise (fun u v => T.graph.depth root u≤T.graph.depth root v))
    (size : steps.length≤core) (count : (sampled steps).length≤oc)
    (floor0 : 0<floor)
    (centerNoGuard : ∀ x,marker x=true→∀ u∈fixed,¬T.graph.Adj x u)
    (centerIndependent : ∀ x,marker x=true→∀ u,marker u=true→¬T.graph.Adj x u)
    (qRate : ∀ y∈W,(targetsInto E Q y).length≤cLoss)
    (dRate : ∀ y∈W,(targetsInto E W y).length≤dLoss)
    (cRate : ∀ y∈Q,(targetsInto E W y).length≤dLoss)
    (fixedRate : ∀ u∈fixed,(targetsInto E W (seed.image u)).length≤fLoss) :
    ∃ R : CoreRun T (debitForest (Edge.graphComplete w) E) fixed seed steps,
      R.localStock Q floor ∧ R.addresses Q W qBan wBan := by
  obtain ⟨R,stock,place,_⟩ := resume_actual_run N marker root seed [] steps seed
    ⟨ids,by simpa using size,by simpa [sampled] using count,ordered,by simp,by simp,tags,by simp [sampled],
      by simp [donorSites],fun _ _ => rfl⟩
    floor0 centerNoGuard centerIndependent qRate dRate cRate fixedRate
  exact ⟨R,stock,place⟩

end BHPT.SmallCore.Assisted
