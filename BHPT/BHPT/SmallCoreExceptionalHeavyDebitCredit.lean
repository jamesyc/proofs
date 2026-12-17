module
public import BHPT.SmallCoreExceptionalHeavyDatedMarch
public import BHPT.SmallCoreExceptionalDonorRates

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.DonorMeters
open Assisted DiffuseOwner Regular.Layout.SpreadMarch
variable {w : Nat} {T : Tree} {G : Graph w} {live : List (Fin T.order)}

private theorem forestLoad_at_least (L : List (Fin w × Nat)) (y : Fin w)
    (k : Nat) (hit : (y,k)∈L) : k≤forestLoad L y := by
  induction L with
  | nil => exact False.elim (List.not_mem_nil hit)
  | cons a A ih =>
    change k≤(if a.1=y then a.2 else 0)+forestLoad A y
    rcases List.mem_cons.mp hit with eq|prior
    · rw [←eq,ite_eq_left rfl]; omega
    · have lower := ih prior
      omega

/-- An original donor invoice covers the literal physical edges from that
donor to the named sites. The charge can be recorded when the donor enters,
before those sites acquire addresses. Each bound uses the same source map. -/
theorem paid_targets_le_original_charge
    (f : PartialEmbedding T.graph G live) (core : live⊆T.coreLabels)
    (Q W : List (Fin w)) (sites : List (Fin T.order)) (own : Edge T.order→Bool)
    (scope : ∀ u∈live,f.image u∈Q→u∈sites) {y : Fin w} (yw : y∈W) :
    (targetsInto (f.payment own) Q y).length≤
      forestLoad (prepay f W (incidenceCost T sites)) y := by
  classical
  let bill := targetsInto (f.payment own) Q y
  change bill.length≤_
  by_cases zero : bill=[]
  · simp [zero]
  obtain ⟨q,qm⟩ := List.exists_mem_of_ne_nil bill zero
  obtain ⟨⟨u,ul,_,_,uy,_,_⟩,_⟩ := actual_debit_contact f own qm
  let allowed := sites.filter (fun v=>decide (T.coreGraph.Adj u v))
  have nd : bill.Nodup := (debit_targets_nodup (f.payment_nodup own) y).filter _
  have covered : bill⊆allowed.map f.image := by
    intro r rm
    obtain ⟨⟨a,al,b,bl,ay,br,edge⟩,rQ⟩ := actual_debit_contact f own rm
    have au := f.injectiveOn al ul (ay.trans uy.symm)
    subst a
    have nb : T.coreGraph.Adj u b :=
      (T.graph.adj_induce T.coreLabels).mpr ⟨edge,core ul,core bl⟩
    exact List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨scope b bl (br.symm ▸ rQ),decide_eq_true nb⟩,br⟩
  have count : bill.length≤incidenceCost T sites u := by
    have h := nd.length_le_of_subset covered
    rw [List.length_map] at h
    unfold incidenceCost
    apply Nat.le_trans h
    apply Nat.le_of_eq
    apply congrArg List.length
    apply List.filter_congr
    intro a _
    congr
  have entry : (y,incidenceCost T sites u)∈prepay f W (incidenceCost T sites) :=
    List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨ul,decide_eq_true (uy.symm ▸ yw)⟩,by rw [uy]⟩
  exact Nat.le_trans count (forestLoad_at_least _ _ _ entry)

end BHPT.SmallCore.ExceptionalSelected.DonorMeters

namespace BHPT.SmallCore.PartialEmbedding
variable {v w : Nat} {S : Graph v} {H G : Graph w} {old full : List (Fin v)}

theorem payment_append_native
    (f₀ : PartialEmbedding S H old) (f : PartialEmbedding S G full)
    (scope : old⊆full) (stable : ∀ u∈old,f.image u=f₀.image u) :
    (f₀.payment (fun _=>true)++f.payment (resumeOwner old)).Perm (f.payment (fun _=>true)) := by
  have prior (e : OwnedSource S old (fun _=>true)) :
      ∃ e' : OwnedSource S full (fun _=>true),e'.val=e.val ∧ f.transport e'=f₀.transport e := by
    have h := mem_ownedSource.mp e.property
    let e' : OwnedSource S full (fun _=>true) := ⟨e.val,mem_ownedSource.mpr ⟨h.1,scope h.2.1,scope h.2.2.1,rfl⟩⟩
    exact ⟨e',rfl,by unfold transport; simp only [e',stable _ h.2.1,stable _ h.2.2.1]⟩
  have nd : (f₀.payment (fun _=>true)++f.payment (resumeOwner old)).Nodup := by
    refine List.nodup_append.mpr ⟨f₀.payment_nodup _,f.payment_nodup _,?_⟩
    intro a am b bm eq
    obtain ⟨r,_,ar⟩ := List.mem_map.mp am
    obtain ⟨s,_,bs⟩ := List.mem_map.mp bm
    obtain ⟨r',rr,rb⟩ := prior r
    have si := mem_ownedSource.mp s.property
    let s' : OwnedSource S full (fun _=>true) :=
      ⟨s.val,mem_ownedSource.mpr ⟨si.1,si.2.1,si.2.2.1,rfl⟩⟩
    have same : f.transport r'=f.transport s' := rb.trans (ar.trans (eq.trans bs.symm))
    have op : r.val=s.val := rr.symm.trans (congrArg Subtype.val (f.transport_injective same))
    rw [←op] at si
    have ri := mem_ownedSource.mp r.property
    simp [resumeOwner,ri.2.1,ri.2.2.1] at si
  apply (List.perm_ext_iff_of_nodup nd (f.payment_nodup _)).mpr
  intro a
  constructor
  · intro hm
    rcases List.mem_append.mp hm with hm|hm
    · obtain ⟨e,_,ea⟩ := List.mem_map.mp hm
      obtain ⟨e',_,eb⟩ := prior e
      exact List.mem_map.mpr ⟨e',List.mem_attach _ _,eb.trans ea⟩
    · obtain ⟨e,_,ea⟩ := List.mem_map.mp hm
      have ei := mem_ownedSource.mp e.property
      let e' : OwnedSource S full (fun _=>true) := ⟨e.val,mem_ownedSource.mpr ⟨ei.1,ei.2.1,ei.2.2.1,rfl⟩⟩
      exact List.mem_map.mpr ⟨e',List.mem_attach _ _,ea⟩
  · intro hm
    obtain ⟨e,_,ea⟩ := List.mem_map.mp hm
    have ei := mem_ownedSource.mp e.property
    by_cases inside : e.val.low∈old ∧ e.val.high∈old
    · let e₀ : OwnedSource S old (fun _=>true) :=
        ⟨e.val,mem_ownedSource.mpr ⟨ei.1,inside.1,inside.2,rfl⟩⟩
      obtain ⟨e',same,ex⟩ := prior e₀
      have eq : e'=e := Subtype.ext same
      rw [eq] at ex
      exact List.mem_append_left _ (List.mem_map.mpr ⟨e₀,List.mem_attach _ _,ex.symm.trans ea⟩)
    · let e' : OwnedSource S full (resumeOwner old) :=
        ⟨e.val,mem_ownedSource.mpr ⟨ei.1,ei.2.1,ei.2.2.1,by simp [resumeOwner,inside]⟩⟩
      exact List.mem_append_right _ (List.mem_map.mpr ⟨e',List.mem_attach _ _,ea⟩)

end BHPT.SmallCore.PartialEmbedding

namespace BHPT.SmallCore.ExceptionalSelected.DonorMeters
open Assisted DiffuseOwner Regular.Layout.SpreadMarch
variable {w : Nat} {Q W : List (Fin w)}

/-- A dated row: a partial frame from a literal original tree, with its
full original named roster (including sites not yet seated). -/
structure PhysicalCreditRow (Q : List (Fin w)) where
  tree : Tree
  host : Graph w
  live : List (Fin tree.order)
  map : PartialEmbedding tree.graph host live
  core : live⊆tree.coreLabels
  roster : List (Fin tree.order)
  visible : ∀ u∈live,map.image u∈Q→u∈roster

def PhysicalCreditRow.debit (r : PhysicalCreditRow Q) :=
  r.map.payment (fun _=>true)

noncomputable def PhysicalCreditRow.charges (r : PhysicalCreditRow Q) (W : List (Fin w)) :=
  prepay r.map W (incidenceCost r.tree r.roster)

theorem PhysicalCreditRow.paid_le_charge (r : PhysicalCreditRow Q) (W : List (Fin w))
    {x : Fin w} (xm : x∈W) :
    (targetsInto r.debit Q x).length≤forestLoad (r.charges W) x :=
  paid_targets_le_original_charge r.map r.core Q W r.roster _ r.visible xm

theorem flat_paid_le_charge (rows : List (PhysicalCreditRow Q)) {x : Fin w} (xm : x∈W) :
    (targetsInto (rows.flatMap PhysicalCreditRow.debit) Q x).length≤
      forestLoad (rows.flatMap (fun r=>r.charges W)) x := by
  induction rows with
  | nil => simp [targetsInto,debitTargets,forestLoad,mass]
  | cons r rs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,target_into_append,List.length_append]
    change _≤mass (r.charges W++rs.flatMap (fun r=>r.charges W)) _
    rw [mass_append_exact]
    exact Nat.add_le_add (r.paid_le_charge W xm) ih

theorem forestLoad_perm {k l : List (Fin w×Nat)} (perm : k.Perm l) (x : Fin w) :
    forestLoad k x=forestLoad l x :=
  (perm.map (fun r : Fin w×Nat=>if r.1=x then r.2 else 0)).sum_nat

/-- One shared exact owner's ledger bounds every physical donor at once.
Existing named rows are not added again when later completed. -/
theorem physical_credit_ledger (rows : List (PhysicalCreditRow Q))
    (background tape : List (Edge w)) (D : DonorMeters w)
    (paid : tape.Perm (background++rows.flatMap PhysicalCreditRow.debit))
    (quoted : D.incidences.Perm (rows.flatMap (fun r=>r.charges W))) :
    ∀ x∈W,(targetsInto tape Q x).length≤
      (targetsInto background Q x).length+forestLoad D.incidences x := by
  intro x xm
  rw [(targets_into_perm paid Q x).length_eq,target_into_append,List.length_append,
    forestLoad_perm quoted]
  exact Nat.add_le_add_left (flat_paid_le_charge rows xm) _

end BHPT.SmallCore.ExceptionalSelected.DonorMeters

namespace BHPT.SmallCore.Regular.Layout.HeavyDatedJob.Receipt
open Assisted DiffuseOwner ExceptionalSelected RegularGreedy
variable {m k : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {T : Tree} {J : Z.HeavyDatedJob T}
  {E : List (Edge (m+1+p))} {Q W qBan wBan : List (Fin (m+1+p))}
  {i : Fin k} {B : HeavyPairBook k (Fin (m+1+p))} {S : Fin (m+1+p)→Nat} {floor : Nat}
  (Rct : Receipt Z J E Q W qBan wBan i B S floor)

/-- The initial and paid lines are the old and complete frames of the exact
same tree. Their original site roster is unchanged, not reconstructed. -/
def creditBefore (oldQ : ∀ u∈J.old,J.seed.image u∈Q→u∈J.originalAux) :
    DonorMeters.PhysicalCreditRow Q :=
  ⟨T,Z.hostGraph,J.old,J.seed,
    fun _ h=>J.fullCore.mem_iff.mp (J.oldInFull Z h),J.originalSelected++J.originalAux,
    fun u um uq=>List.mem_append_right _ (oldQ u um uq)⟩

noncomputable def creditAfter (oldQ : ∀ u∈J.old,J.seed.image u∈Q→u∈J.originalAux)
    (off : ∀ x∈W,x∉Q) : DonorMeters.PhysicalCreditRow Q where
  tree := T
  host := J.seed.ownResidual (Z.internalDebits++E)
  live := J.fullLive
  map := Rct.placement
  core := fun _ h=>J.fullCore.mem_iff.mp h
  roster := J.originalSelected++J.originalAux
  visible := by
    intro u um uq
    rcases List.mem_append.mp um with new|old
    · have appear : u∈J.todo.map Prod.fst := by simpa only [List.map_reverse,List.mem_reverse] using new
      rcases (roster_split J.todo u).mp appear with s|d
      · exact List.mem_append_left _ (J.selectedExact ▸ s)
      · exact False.elim (off _ (Rct.donors u d).1 uq)
    · exact List.mem_append_right _ (oldQ u old (Rct.preserved u old ▸ uq))

theorem credit_debit_perm (oldQ : ∀ u∈J.old,J.seed.image u∈Q→u∈J.originalAux)
    (off : ∀ x∈W,x∉Q) :
    ((creditBefore Z (J:=J) oldQ).debit++Rct.placement.payment (PartialEmbedding.resumeOwner J.old)).Perm
      (creditAfter Z Rct oldQ off).debit :=
  PartialEmbedding.payment_append_native J.seed Rct.placement (J.oldInFull Z) Rct.preserved

theorem credit_charge_perm (oldQ : ∀ u∈J.old,J.seed.image u∈Q→u∈J.originalAux)
    (off : ∀ x∈W,x∉Q) :
    ((creditAfter Z Rct oldQ off).charges W).Perm
      ((DonorMeters.originalDonors (Rct.newOriginal Z) W J.root J.originalSelected J.originalAux []).incidences++
      (creditBefore Z (J:=J) oldQ).charges W) := by
  have live : J.fullLive.Perm (J.todo.map Prod.fst++J.old) := by
    change (J.todo.reverse.map Prod.fst++J.old).Perm _
    exact ((List.reverse_perm _).map _).append_right _
  exact DonorMeters.prepay_original_append Rct.placement J.seed (Rct.newOriginal Z) W _
    live Rct.preserved (fun _ _=>rfl)

theorem credit_advance_ledger (oldQ : ∀ u∈J.old,J.seed.image u∈Q→u∈J.originalAux)
    (off : ∀ x∈W,x∉Q)
    (L K : List (DonorMeters.PhysicalCreditRow Q)) (back : List (Edge (m+1+p)))
    (D₀ : DonorMeters (m+1+p))
    (dated : E.Perm (back++(L++creditBefore Z (J:=J) oldQ::K).flatMap DonorMeters.PhysicalCreditRow.debit))
    (quote : D₀.incidences.Perm
      ((L++creditBefore Z (J:=J) oldQ::K).flatMap (fun r=>r.charges W))) :
    Rct.after.Perm (back++(L++creditAfter Z Rct oldQ off::K).flatMap DonorMeters.PhysicalCreditRow.debit) ∧
      (Rct.nextMeter Z D₀).incidences.Perm
        ((L++creditAfter Z Rct oldQ off::K).flatMap (fun r=>r.charges W)) := by
  let old := creditBefore Z (J:=J) oldQ
  let out := creditAfter Z Rct oldQ off
  let prev := L.flatMap DonorMeters.PhysicalCreditRow.debit
  let post := K.flatMap DonorMeters.PhysicalCreditRow.debit
  let extra := Rct.placement.payment (PartialEmbedding.resumeOwner J.old)
  let ticks := (DonorMeters.originalDonors (Rct.newOriginal Z) W J.root J.originalSelected J.originalAux []).incidences
  let lp := L.flatMap (fun r=>r.charges W)
  let kp := K.flatMap (fun r=>r.charges W)
  have dates : E.Perm (back++prev++old.debit++post) := by
    simpa only [List.flatMap_append,List.flatMap_cons,List.append_assoc] using dated
  have q : D₀.incidences.Perm (lp++old.charges W++kp) := by
    simpa only [List.flatMap_append,List.flatMap_cons,List.append_assoc] using quote
  constructor
  · have p := Rct.exact.trans (dates.append_right extra)
    have move := (List.perm_append_comm (l₁:=post) (l₂:=extra)).append_left (back++prev++old.debit)
    have repl := ((credit_debit_perm Z Rct oldQ off).append_right post).append_left (back++prev)
    apply p.trans
    simpa only [List.flatMap_append,List.flatMap_cons,List.append_assoc] using
      (show ((back++prev++old.debit++post)++extra).Perm ((back++prev)++out.debit++post) from
        (by
          have a : ((back++prev++old.debit)++post++extra).Perm ((back++prev++old.debit)++extra++post) := by
            simpa only [List.append_assoc] using move
          have b : ((back++prev++old.debit)++extra++post).Perm ((back++prev)++out.debit++post) := by
            simpa only [List.append_assoc] using repl
          exact a.trans b))
  · change (ticks++D₀.incidences).Perm _
    have mv := (List.perm_append_comm (l₁:=ticks) (l₂:=lp)).append_right (old.charges W++kp)
    have ins := ((credit_charge_perm Z Rct oldQ off).symm.append_right kp).append_left lp
    apply (q.append_left ticks).trans
    simpa only [List.flatMap_append,List.flatMap_cons,List.append_assoc] using
      (show (ticks++(lp++old.charges W++kp)).Perm (lp++out.charges W++kp) from
        (by
          have a : (ticks++(lp++old.charges W++kp)).Perm (lp++ticks++old.charges W++kp) := by
            simpa only [List.append_assoc] using mv
          have b : (lp++ticks++old.charges W++kp).Perm (lp++out.charges W++kp) := by
            simpa only [List.append_assoc] using ins
          exact a.trans b))

end BHPT.SmallCore.Regular.Layout.HeavyDatedJob.Receipt
