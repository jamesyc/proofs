module
public import BHPT.SmallCoreExceptionalHeavyNativeMarch

@[expose] public section

namespace BHPT.SmallCore.PartialEmbedding
variable {v w : Nat} {G : Graph v} {Host H : Graph w} {L M : List (Fin v)}

/-- Same original named frame and map: the list presentation cannot
change physical edge ownership. -/
theorem payment_reindexed (f : PartialEmbedding G Host L) (h : PartialEmbedding G H M)
    (same : ∀ u,u∈L↔u∈M) (identical : ∀ u∈L,f.image u=h.image u) (owner : Edge v→Bool) :
    (f.payment owner).Perm (h.payment owner) := by
  have preserving (f : PartialEmbedding G Host L) (h : PartialEmbedding G H M)
      (same : ∀ u,u∈L↔u∈M) (identical : ∀ u∈L,f.image u=h.image u) :
      f.payment owner⊆h.payment owner := by
    intro x xm
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp xm
    have p := mem_ownedSource.mp e.property
    let z : OwnedSource G M owner := ⟨e.val,mem_ownedSource.mpr ⟨p.1,(same _).mp p.2.1,(same _).mp p.2.2.1,p.2.2.2⟩⟩
    refine List.mem_map.mpr ⟨z,List.mem_attach _ _,?_⟩
    unfold transport
    simp only [z,identical _ p.2.1,identical _ p.2.2.1]
  apply (List.perm_ext_iff_of_nodup (f.payment_nodup _) (h.payment_nodup _)).mpr
  intro e
  exact ⟨fun he=>preserving f h same identical he,by
    intro he
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp he
    have p := mem_ownedSource.mp z.property
    let c : OwnedSource G L owner :=
      ⟨z.val,mem_ownedSource.mpr ⟨p.1,(same _).mpr p.2.1,(same _).mpr p.2.2.1,p.2.2.2⟩⟩
    refine List.mem_map.mpr ⟨c,List.mem_attach _ _,?_⟩
    unfold transport
    simp only [c,identical _ ((same _).mpr p.2.1),identical _ ((same _).mpr p.2.2.1)]⟩

open Regular.Layout.SpreadMarch in
theorem prepay_reindexed {T : Tree} {L M : List (Fin T.order)}
    (f : PartialEmbedding T.graph Host L) (h : PartialEmbedding T.graph H M)
    (same : L.Perm M) (identical : ∀ u∈L,f.image u=h.image u)
    (Q : List (Fin w)) (price : Fin T.order→Nat) :
    (prepay f Q price).Perm (prepay h Q price) := by
  unfold prepay
  have eq : L.filter (fun u=>decide (f.image u∈Q))=L.filter (fun u=>decide (h.image u∈Q)) :=
    List.filter_congr (fun u hu=>by rw [identical u hu])
  let V := L.filter (fun u=>decide (f.image u∈Q))
  have read :
      V.map (fun u=>(f.image u,price u))=V.map (fun u=>(h.image u,price u)) := by
    apply List.map_congr_left
    intro u um
    rw [identical u (List.mem_filter.mp um).1]
  change (V.map _).Perm _
  rw [read]
  dsimp [V]
  rw [eq]
  exact (same.filter _).map _

end BHPT.SmallCore.PartialEmbedding

namespace BHPT.SmallCore.Regular.Layout.HeavyDateRoster
open Assisted DiffuseOwner ExceptionalSelected RegularGreedy Regular.Layout.SpreadMarch
variable {m k : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool}
  (Z : Layout G F D n R δ β p qual)
local notation "N" => (m+1+p)
variable {trees : Family k} (A : Z.HeavyDateRoster trees)
variable {C : Fin 3→List (Fin (m+1+p))} {Q W : List (Fin (m+1+p))}

structure CompletedRow (C : Fin 3→List (Fin N)) (Q W : List (Fin N)) (i : Fin k) where
  placed : PartialEmbedding (trees i).graph Z.hostGraph (jobs Z A C i).fullLive
  cover : (jobs Z A C i).fullLive.Perm (trees i).coreLabels
  kept : ∀ u∈A.old i,placed.image u=(A.image i).image u
  newScope : ∀ u∈(jobs Z A C i).fullLive,u∉A.old i→placed.image u∈Q++W
  selected : ∀ u∈(A.date i).selected,placed.image u∈Q
  enteredDonors : ∀ u∈donorSites (jobs Z A C i).todo,placed.image u∈W
  deltas : List (Edge N)
  tips : List (Fin N×Nat)
  degrees : List (Fin N×Nat)
  tipOriginal : (prepay (A.image i) W (tipCount (trees i))++tips).Perm (prepay placed W (tipCount (trees i)))
  degreeOriginal : (prepay (A.image i) W (trees i).coreGraph.degree++degrees).Perm (prepay placed W (trees i).coreGraph.degree)
  original : ((A.image i).payment (fun _=>true)++deltas).Perm (placed.payment (fun _=>true))

noncomputable def CompletedRow.ofPostNative {world next : Z.HeavyWorld k} {i : Fin k} {ban : List (Fin N)}
    (post : NativeGuard.PostNative Z (jobs Z A C i) world next Q W ban) :
    CompletedRow Z A C Q W i := by
  let J := jobs Z A C i
  let out := post.embedding.overComplete
  have date : ∀ u,u∈J.old↔u∈A.old i := by
    intro u
    change u∈(A.date i).done.map Prod.fst++(A.date i).aux↔_
    rw [(A.date i).done_names]; exact (A.date i).oldNames.mem_iff
  refine ⟨out,J.fullCore,fun u um=>post.fixed u ((date u).mpr um),?_,?_,
    fun u um=>(post.donors u um).1,post.embedding.payment (PartialEmbedding.resumeOwner J.old),
    prepay (post.suffix Z) W (tipCount (trees i)),prepay (post.suffix Z) W (trees i).coreGraph.degree,?_,?_,?_⟩
  · intro u um off
    have later : u∈J.todo.reverse.map Prod.fst :=
      (List.mem_append.mp um).resolve_right (fun h=>off ((date u).mp h))
    have site : u∈J.todo.map Prod.fst := by simpa only [List.map_reverse,List.mem_reverse] using later
    rcases (roster_split J.todo u).mp site with chosen|donor
    · exact List.mem_append_left _ (post.centers u (J.selectedExact ▸ chosen))
    · exact List.mem_append_right _ (post.donors u donor).1
  · intro u um
    exact post.centers u ((A.date i).sampled_todo.mem_iff.mpr um)
  · have liveNames : J.old.Perm (A.old i) := by
      change ((A.date i).done.map Prod.fst++(A.date i).aux).Perm _
      rw [(A.date i).done_names]
      exact (A.date i).oldNames
    have known := PartialEmbedding.prepay_reindexed (A.image i) J.seed liveNames.symm
      (fun _ _=>rfl) W (tipCount (trees i))
    exact (known.append_right _).trans (List.perm_append_comm.trans (post.suffix_invoice Z W (tipCount (trees i))).symm)
  · have liveNames : J.old.Perm (A.old i) := by
      change ((A.date i).done.map Prod.fst++(A.date i).aux).Perm _
      rw [(A.date i).done_names]
      exact (A.date i).oldNames
    have known := PartialEmbedding.prepay_reindexed (A.image i) J.seed liveNames.symm
      (fun _ _=>rfl) W (trees i).coreGraph.degree
    exact (known.append_right _).trans (List.perm_append_comm.trans (post.suffix_invoice Z W (trees i).coreGraph.degree).symm)
  · have e := PartialEmbedding.payment_reindexed (A.image i) J.seed
      (fun u=>(date u).symm) (fun _ _=>rfl) (fun _=>true)
    have full : (post.embedding.payment (fun _=>true)).Perm (out.payment (fun _=>true)) := .refl _
    exact (e.append_right _).trans ((PartialEmbedding.payment_append_native J.seed post.embedding (J.oldInFull Z) post.fixed).trans full)

noncomputable def CompletedRow.ofReceipt {floor : Nat} {world : Z.HeavyWorld k} {i : Fin k} {ban : List (Fin N)}
    (row : HeavyDatedJob.TraceReceipt Z (jobs Z A C i) (E:=world.paid) (Q:=Q) (W:=W)
      (i:=i) (B:=world.pairs) (S:=world.loads) (wBan:=ban) (floor:=floor)) :
    CompletedRow Z A C Q W i := by
  let rct := row.paid
  let next : Z.HeavyWorld k :=
    ⟨rct.after,rct.march,rct.nextBook,final world.loads rct.bill,rct.nextMeter Z world.meter⟩
  let post : NativeGuard.PostNative Z (jobs Z A C i) world next Q W ban :=
    ⟨rct.placement,rct.preserved,fun u um=>(rct.centers u um).1,rct.donors,rct.exact,
      fun x=>by rw [show next.loads x=final world.loads rct.bill x from rfl,final_bill_sum,
        exact_mapped_bill rct.bill _ _ _ rct.readback rct.charged]⟩
  exact CompletedRow.ofPostNative Z A post

theorem CompletedRow.payment_touches_donor {i : Fin k}
    (r : CompletedRow Z A C Q W i)
    (oldDonors : ∀ u∈(A.date i).donors,(A.image i).image u∈W)
    {e : Edge N} (hm : e∈r.placed.payment (fun _=>true)) :
    e.low∈W ∨ e.high∈W := by
  have known (u : Fin (trees i).order) (um : u∈(jobs Z A C i).fullLive) (away : r.placed.image u∉W) :
      u∈(A.date i).selected++(A.date i).aux := by
    rcases List.mem_append.mp um with entered|old
    · have site : u∈(jobs Z A C i).todo.map Prod.fst := by
        simpa only [List.map_reverse,List.mem_reverse] using entered
      rcases (roster_split _ u).mp site with h|h
      · exact List.mem_append_left _ ((A.date i).sampled_todo.mem_iff.mp h)
      · exact False.elim (away (r.enteredDonors u h))
    · change u∈(A.date i).done.map Prod.fst++(A.date i).aux at old
      rw [(A.date i).done_names] at old
      rcases List.mem_append.mp old with donor|aux
      · exact False.elim (away ((r.kept u ((A.date i).oldNames.mem_iff.mp (List.mem_append_left _ donor))).symm ▸ oldDonors u donor))
      · exact List.mem_append_right _ aux
  classical
  apply Classical.byContradiction
  intro nope
  have miss : e.low∉W ∧ e.high∉W := by simpa only [not_or] using nope
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hm
  have orig := PartialEmbedding.mem_ownedSource.mp z.property
  have adj : (trees i).graph.Adj z.val.low z.val.high := ⟨z.val,orig.1,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨lu,hv⟩ | ⟨hv,lu⟩ := r.placed.transport_ends z
  · exact (A.date i).independent _ (known _ orig.2.1 (lu ▸ miss.1)) _
      (known _ orig.2.2.1 (hv ▸ miss.2)) adj
  · exact (A.date i).independent _ (known _ orig.2.1 (hv ▸ miss.2)) _
      (known _ orig.2.2.1 (lu ▸ miss.1)) adj


theorem CompletedRow.delta_touches_donor {i : Fin k}
    (r : CompletedRow Z A C Q W i)
    (oldDonors : ∀ u∈(A.date i).donors,(A.image i).image u∈W)
    {e : Edge N} (hm : e∈r.deltas) : e.low∈W ∨ e.high∈W :=
  r.payment_touches_donor Z A oldDonors (r.original.mem_iff.mp (List.mem_append_right _ hm))

namespace TracedRun
variable {A : Z.HeavyDateRoster trees} {C : Fin 3→List (Fin (m+1+p))}
variable {floor : Nat} {I : List (Fin k)} {start stop : Z.HeavyWorld k}

noncomputable def completed :
    {I : List (Fin k)}→{start stop : Z.HeavyWorld k}→TracedRun Z A C Q W floor I start stop →
      List ((i : Fin k)× CompletedRow Z A C Q W i)
  | _,_,_,.done _ => []
  | i::_,_,_,.add _ paid tail => ⟨i,CompletedRow.ofReceipt Z A paid⟩::completed tail

theorem completed_names (run : TracedRun Z A C Q W floor I start stop) :
    (run.completed Z).map Sigma.fst=I := by
  induction run with
  | done => rfl
  | @add i rest start stop ban paid tail ih =>
    change i::(tail.completed Z).map Sigma.fst=i::rest
    rw [ih]

theorem completed_debits (run : TracedRun Z A C Q W floor I start stop) :
    stop.paid.Perm (start.paid++(run.completed Z).flatMap (fun r=>r.2.deltas)) := by
  induction run with
  | done => simpa only [completed,List.flatMap_nil,List.append_nil] using List.Perm.refl _
  | @add i rest start stop ban row tail ih =>
    exact ih.trans (by
      change (row.paid.after++(tail.completed Z).flatMap (fun r=>r.2.deltas)).Perm _
      simp only [completed,List.flatMap_cons]
      change (row.paid.after++(tail.completed Z).flatMap (fun r=>r.2.deltas)).Perm
        (start.paid++(row.paid.placement.payment (PartialEmbedding.resumeOwner (jobs Z A C i).old)++
          (tail.completed Z).flatMap (fun r=>r.2.deltas)))
      simpa only [List.append_assoc] using row.paid.exact.append_right _)

theorem completed_at (run : TracedRun Z A C Q W floor I start stop) {i : Fin k} (hi : i∈I) :
    ∃ r : CompletedRow Z A C Q W i, ⟨i,r⟩∈run.completed Z := by
  have existsIn : i∈(run.completed Z).map Sigma.fst := by rwa [run.completed_names Z]
  obtain ⟨r,rm,eq⟩ := List.mem_map.mp existsIn
  obtain ⟨j,row⟩ := r
  change j=i at eq
  subst j
  exact ⟨row,rm⟩

theorem issued_off (run : TracedRun Z A C Q W floor I start stop)
    (P : Fin k→List (Fin N×Nat)) (i : Fin k) (away : i∉I) :
    run.selected_issued Z P i=P i := by
  induction run generalizing P with
  | done => rfl
  | @add j rest start stop ban row tail ih =>
    have no : i≠j := fun h=>away (List.mem_cons.mpr (.inl h))
    have missing : i∉rest := fun h=>away (List.mem_cons_of_mem _ h)
    change tail.selected_issued Z (fun t=>if t=j then
        (row.paid.bill.map (fun e=>(e.host,e.weight))).reverse++P t else P t) i=_
    exact (ih _ missing).trans (ite_eq_right no)

theorem issued_from_completed (run : TracedRun Z A C Q W floor I start stop)
    (P : Fin k→List (Fin N×Nat)) (nd : I.Nodup) (i : Fin k) (row : CompletedRow Z A C Q W i)
    (ing : ⟨i,row⟩∈run.completed Z) :
    (run.selected_issued Z P i).Perm
      (((A.date i).selected.map (fun u=>(row.placed.image u,tipCount (trees i) u)))++P i) := by
  induction run generalizing P with
  | done => exact False.elim (List.not_mem_nil ing)
  | @add j rest start stop ban paid tail ih =>
    have nodes := List.nodup_cons.mp nd
    change ⟨i,row⟩∈⟨j,CompletedRow.ofReceipt Z A paid⟩::tail.completed Z at ing
    rcases List.mem_cons.mp ing with here|later
    · have e : i=j := congrArg Sigma.fst here
      subst j
      have eq : row=CompletedRow.ofReceipt Z A paid := by
        injection here with h
      subst row
      let new := fun t=>if t=i then (paid.paid.bill.map (fun e=>(e.host,e.weight))).reverse++P t else P t
      change (tail.selected_issued Z new i).Perm _
      rw [issued_off Z tail new i nodes.1]
      have e : new i=(paid.paid.bill.map (fun e=>(e.host,e.weight))).reverse++P i := ite_eq_left rfl
      rw [e]
      rw [exact_mapped_bill _ _ _ _ paid.paid.readback paid.paid.charged]
      apply List.Perm.append_right
      apply (List.reverse_perm _).trans
      exact (A.date i).sampled_todo.map _
    · have no : i≠j := by
        intro e; subst i
        have m : j∈(tail.completed Z).map Sigma.fst := List.mem_map.mpr ⟨_,later,rfl⟩
        rw [completed_names Z tail] at m
        exact nodes.1 m
      let new := fun t=>if t=j then (paid.paid.bill.map (fun e=>(e.host,e.weight))).reverse++P t else P t
      change (tail.selected_issued Z new i).Perm _
      have found := ih new nodes.2 later
      have old : new i=P i := ite_eq_right no
      rwa [old] at found

theorem selected_issued_read (run : TracedRun Z A C Q W floor I start stop)
    (P : Fin k→List (Fin N×Nat)) (read : ∀ x,start.loads x=Series (fun i=>forestLoad (P i) x)) :
    ∀ x,stop.loads x=Series (fun i=>forestLoad (run.selected_issued Z P i) x) := by
  induction run generalizing P with
  | done => exact read
  | @add i rest start stop ban row tail ih =>
    let L := row.paid.bill.map (fun e=>(e.host,e.weight))
    let A' := fun t=>if t=i then L.reverse++P t else P t
    change ∀ x,stop.loads x=Series (fun j=>forestLoad (tail.selected_issued Z A' j) x)
    apply ih
    intro x
    change final start.loads row.paid.bill x=Series (fun j=>forestLoad (A' j) x)
    rw [final_bill_sum]
    have eq : (fun j=>forestLoad (A' j) x)=
        (fun j=>forestLoad (P j) x+(if i=j then forestLoad L x else 0)) := by
      funext j
      by_cases same : j=i
      · subst j
        have v : forestLoad (L.reverse++P i) x=forestLoad L x+forestLoad (P i) x :=
          (mass_append_exact _ _ _).trans (congrArg (·+forestLoad (P i) x) (forestLoad_reverse L x))
        simpa [A',Nat.add_comm] using v
      · simp [A',same,Ne.symm same]
    rw [eq,series_add,series_point,read]

theorem atGuest_off (run : TracedRun Z A C Q W floor I start stop) (i : Fin k) (away : i∉I) :
    stop.pairs.atGuest i=start.pairs.atGuest i := by
  induction run with
  | done => rfl
  | @add j rest start stop ban row tail ih =>
    have no : i≠j := fun h=>away (List.mem_cons.mpr (.inl h))
    exact (ih (fun h=>away (List.mem_cons_of_mem _ h))).trans (row.paid.rest i no).1

theorem atGuest_from_completed (run : TracedRun Z A C Q W floor I start stop)
    (nd : I.Nodup) (i : Fin k) (row : CompletedRow Z A C Q W i) (inList : ⟨i,row⟩∈run.completed Z) :
    (stop.pairs.atGuest i).Perm (((A.date i).selected.map row.placed.image)++start.pairs.atGuest i) := by
  induction run with
  | done => exact False.elim (List.not_mem_nil inList)
  | @add j rest start stop ban paid tail ih =>
    have nodes := List.nodup_cons.mp nd
    change ⟨i,row⟩∈⟨j,CompletedRow.ofReceipt Z A paid⟩::tail.completed Z at inList
    rcases List.mem_cons.mp inList with here|later
    · have e : i=j := congrArg Sigma.fst here
      subst j
      have eq : row=CompletedRow.ofReceipt Z A paid := by injection here with h
      subst row
      have read := atGuest_off Z tail i nodes.1
      change stop.pairs.atGuest i=paid.paid.nextBook.atGuest i at read
      rw [read,paid.paid.atI]
      apply List.Perm.append_right
      exact (List.reverse_perm _).trans ((A.date i).sampled_todo.map _)
    · have no : i≠j := by
        intro e; subst i
        have m : j∈(tail.completed Z).map Sigma.fst := List.mem_map.mpr ⟨_,later,rfl⟩
        rw [completed_names Z tail] at m
        exact nodes.1 m
      have eq := ih nodes.2 later
      change (stop.pairs.atGuest i).Perm (((A.date i).selected.map row.placed.image)++paid.paid.nextBook.atGuest i) at eq
      rwa [(paid.paid.rest i no).1] at eq

theorem atGuest_actual_iff (run : TracedRun Z A C Q W floor I start stop)
    (nd : I.Nodup) (i : Fin k) (row : CompletedRow Z A C Q W i) (inList : ⟨i,row⟩∈run.completed Z)
    (oldAux : ∀ x∈Q, x∈start.pairs.atGuest i ↔ x∈((A.date i).aux.map (A.image i).image))
    (oldDonors : ∀ u∈(A.date i).donors,(A.image i).image u∈W) (apart : ∀ x∈W,x∉Q)
    {x : Fin N} (inQ : x∈Q) :
    x∈stop.pairs.atGuest i ↔ x∈((jobs Z A C i).fullLive.map row.placed.image) := by
  rw [(atGuest_from_completed Z run nd i row inList).mem_iff,List.mem_append]
  constructor
  · rintro (sel|old)
    · obtain ⟨u,um,eq⟩ := List.mem_map.mp sel
      exact List.mem_map.mpr ⟨u,HeavyDatedJob.Receipt.todo_to_live Z (J:=jobs Z A C i) _
        ((roster_split _ u).mpr (.inl ((A.date i).sampled_todo.mem_iff.mpr um))),eq⟩
    · obtain ⟨u,um,eq⟩ := List.mem_map.mp ((oldAux x inQ).mp old)
      have prior : u∈A.old i := (A.date i).oldNames.mem_iff.mp (List.mem_append_right _ um)
      have known : u∈(jobs Z A C i).old := by
        change u∈(A.date i).done.map Prod.fst++(A.date i).aux
        rw [(A.date i).done_names]
        exact List.mem_append_right _ um
      exact List.mem_map.mpr ⟨u,(jobs Z A C i).oldInFull Z known,(row.kept u prior).trans eq⟩
  · intro occurs
    obtain ⟨u,um,eq⟩ := List.mem_map.mp occurs
    rcases List.mem_append.mp um with new|old
    · have site : u∈(jobs Z A C i).todo.map Prod.fst := by simpa only [List.map_reverse,List.mem_reverse] using new
      rcases (roster_split _ u).mp site with selected|donor
      · exact .inl (List.mem_map.mpr ⟨u,(A.date i).sampled_todo.mem_iff.mp selected,eq⟩)
      · exact False.elim (apart _ (row.enteredDonors u donor) (eq.symm ▸ inQ))
    · change u∈(A.date i).done.map Prod.fst++(A.date i).aux at old
      rw [(A.date i).done_names] at old
      have prior := (A.date i).oldNames.mem_iff.mp old
      have eq' := (row.kept u prior).symm.trans eq
      rcases List.mem_append.mp old with don|au
      · exact False.elim (apart _ (oldDonors u don) (eq'.symm ▸ inQ))
      · exact .inr ((oldAux x inQ).mpr (List.mem_map.mpr ⟨u,au,eq'⟩))

theorem completed_tips (run : TracedRun Z A C Q W floor I start stop) :
    run.tipDeltas Z=(run.completed Z).flatMap (fun r=>r.2.tips) := by
  induction run with
  | done => rfl
  | @add i rest start stop ban row tail ih =>
    simp only [tipDeltas,completed,List.flatMap_cons]
    exact congrArg (List.append _) ih

theorem completed_degrees (run : TracedRun Z A C Q W floor I start stop) :
    run.degreeDeltas Z=(run.completed Z).flatMap (fun r=>r.2.degrees) := by
  induction run with
  | done => rfl
  | @add i rest start stop ban row tail ih =>
    simp only [degreeDeltas,completed,List.flatMap_cons]
    exact congrArg (List.append _) ih

end TracedRun
end BHPT.SmallCore.Regular.Layout.HeavyDateRoster
