module
public import BHPT.SmallCoreActualSelectedJoinRates
public import BHPT.SmallCoreExceptionalHeavyCompletedRows
public import BHPT.SmallCoreSelectedPaidScope

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted MultiLeaf DiffuseOwner ExceptionalSelected ExceptionalSpread
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n p : Nat}
  {β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n Paper.R Paper.δ β p qual)
  (A : Z.NativeAuxTape) (P : Z.NamedSelectedPrefix A)
local notation "N" => (m+1+p)
local notation "K" => A.U.length
local notation "Q" => (Z.exceptionPassive++A.U)
local notation "W" => Z.restLabels
local notation "V" => (Q++W)
local notation "J" => (fun i : Fin K => Z.exceptionalFamily (A.U.get i))

noncomputable def selectedRoster (c : ∀ i : Fin K,Fin ((J i).order)→Fin 3) : Z.HeavyDateRoster J where
  old := fun i=>((P.family Z A).row i).old
  image := fun i=>((P.family Z A).row i).core
  date := fun i=>((P.family Z A).row i).date
  kind := c

theorem oldFrames_scope (i u) (um : u∈((P.family Z A).row i).old) : ((P.family Z A).row i).core.image u∈V := by
  rcases List.mem_append.mp (((P.family Z A).row i).date.oldNames.mem_iff.mpr um) with donor|aux
  · exact List.mem_append_right _ ((P.family Z A).donorAncestors i u donor)
  · rcases List.mem_append.mp (P.aux_on_panel Z A i u aux) with active|passive
    · exact List.mem_append_left _ (List.mem_append_right _ active)
    · exact List.mem_append_left _ (List.mem_append_left _ passive)

theorem actual_terminal_row_unique {k : Nat} {α : Fin k→Type}
    (rows : List (Sigma α)) (names : (rows.map Sigma.fst).Nodup)
    {i : Fin k} {r s : α i} (hr : Sigma.mk i r∈rows) (hs : Sigma.mk i s∈rows) : r=s := by
  obtain ⟨j,hj⟩ := List.get_of_mem hr
  obtain ⟨l,hl⟩ := List.get_of_mem hs
  have eq : (rows.map Sigma.fst)[j.val]'(by simp)=(rows.map Sigma.fst)[l.val]'(by simp) := by
    simp only [List.getElem_map,←List.get_eq_getElem,hj,hl]
  have same : j=l := Fin.ext (names.eq_of_getElem_eq _ _ eq)
  exact eq_of_heq ((Sigma.mk.inj (hj.symm.trans (same ▸ hl))).2)

private theorem named_fiber_index {k : Nat} {α : Fin k→Type}
    (rows : List ((i : Fin k)×α i)) (names : (rows.map Sigma.fst).Perm (List.finRange k)) :
    ∃ f : ∀ i,α i,(∀ i,⟨i,f i⟩∈rows) ∧
      ((List.finRange k).map (fun i=>(Sigma.mk i (f i) : Sigma α))).Perm rows := by
  classical
  have named (i : Fin k) : ∃ r : α i,⟨i,r⟩∈rows := by
    obtain ⟨v,vm,eq⟩ := List.mem_map.mp (names.mem_iff.mpr (List.mem_finRange i))
    obtain ⟨j,r⟩ := v
    change j=i at eq
    subst j
    exact ⟨r,vm⟩
  let f (i) := Classical.choose (named i)
  have hit (i) : ⟨i,f i⟩∈rows := Classical.choose_spec (named i)
  have nd := names.nodup_iff.mpr (List.nodup_finRange k)
  have inj (x y : (i : Fin k)×α i) (hx : x∈rows) (hy : y∈rows) (eq : x.1=y.1) : x=y := by
    obtain ⟨i,hi⟩ := List.get_of_mem hx
    obtain ⟨j,hj⟩ := List.get_of_mem hy
    have e : (rows.map Sigma.fst)[i.val]'(by simp)=(rows.map Sigma.fst)[j.val]'(by simp) := by
      simpa only [List.getElem_map,←List.get_eq_getElem,hi,hj] using eq
    have ij : i=j := Fin.ext (nd.eq_of_getElem_eq _ _ e)
    exact hi.symm.trans (ij ▸ hj)
  have one : ((List.finRange k).map (fun i=>(Sigma.mk i (f i) : Sigma α))).Nodup :=
    List.Pairwise.map _ (fun _ _ neq eql=>neq (congrArg Sigma.fst eql)) (List.nodup_finRange _)
  have two : rows.Nodup := List.Pairwise.of_map Sigma.fst
    (fun _ _ h eq=>h (congrArg Sigma.fst eq)) nd
  have all := (List.perm_ext_iff_of_nodup one two).mpr (fun x=> by
    constructor
    · intro hm
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
      exact hit i
    · intro hm
      have eq : ⟨x.1,f x.1⟩=x := inj _ _ (hit _) hm rfl
      exact List.mem_map.mpr ⟨x.1,List.mem_finRange _,eq⟩)
  exact ⟨f,hit,all⟩

private theorem rejoin_tagged_debits {γ : Type} (L : List α) (f s d z : α→List γ)
    (invoice : ∀ i∈L,(f i++d i).Perm (z i)) :
    (L.flatMap (fun i=>f i++s i)++L.flatMap d).Perm (L.flatMap (fun i=>z i++s i)) := by
  induction L with
  | nil => exact .nil
  | cons i tail ih =>
    simp only [List.flatMap_cons]
    have a : ((f i++s i)++tail.flatMap (fun i=>f i++s i)++(d i++tail.flatMap d)).Perm
        ((f i++d i)++s i++(tail.flatMap (fun i=>f i++s i)++tail.flatMap d)) := by
      have swap := (List.perm_append_comm (l₁:=s i++tail.flatMap (fun i=>f i++s i)) (l₂:=d i))
      simpa only [List.append_assoc] using (swap.append_left (f i)).append_right (tail.flatMap d)
    exact a.trans (by
      rw [List.append_assoc]
      simpa only [List.append_assoc] using ((invoice i List.mem_cons_self).append_right (s i)).append
        (ih (fun j h=>invoice j (List.mem_cons_of_mem _ h))))

/-- Exact completed original cores are indexed once, from the
joint chronological heavy/light receipts. The Hall stock and original
full-edge invoice are proved from the same trace. -/
theorem original_completion_of_rows {k : Nat}
    (c : ∀ i : Fin K,Fin ((J i).order)→Fin 3) (cells : Fin 3→List (Fin N))
    (done : List ((i : Fin K)×HeavyDateRoster.CompletedRow Z (Z.selectedRoster A P c) cells A.U W i))
    (names : (done.map Sigma.fst).Perm (List.finRange K))
    {paid : List (Edge N)}
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits paid)
    (bill : paid.Perm (P.after++done.flatMap (fun d=>d.2.deltas)))
    (bound : ∀ y∈W,(targetsInto (Z.internalDebits++paid) W y).length≤
      (List.length W)/6+coreBudget n Paper.R+width n Paper.R)
    (tipsW : ∀ y∈W,forestLoad (done.flatMap (fun d=>tipCharge d.2.placed W)) y≤
      Paper.actualOldSlack n+k/2)
    (tipsQ : ∀ y∈Q,forestLoad (done.flatMap (fun d=>tipCharge d.2.placed Q)) y≤k) :
    ∃ X : Z.OriginalSelectedCompletion A ((P.family Z A).row) k,
      ∃ f : ∀ i,HeavyDateRoster.CompletedRow Z (Z.selectedRoster A P c) cells A.U W i,
        (∀ i, ⟨i,f i⟩∈done) ∧
        (∀ i,X.live i=(HeavyDateRoster.jobs Z (Z.selectedRoster A P c) cells i).fullLive) ∧
        (∀ i u,(X.placed i).image u=(f i).placed.image u) := by
  obtain ⟨f,seen,perm⟩ := named_fiber_index done names
  let d := fun i : Fin K=>(f i).deltas
  have deltaPerm : ((List.finRange K).flatMap d).Perm (done.flatMap (fun j=>j.2.deltas)) := by
    simpa only [List.flatMap_def,List.map_map,Function.comp_def,d] using
      (perm.map (fun j=>j.2.deltas)).flatten
  have newW : ∀ e∈done.flatMap (fun j=>j.2.deltas), e.low∈W∨e.high∈W := by
    intro e em
    obtain ⟨r,rm,hm⟩ := List.mem_flatMap.mp em
    exact r.2.delta_touches_donor Z (Z.selectedRoster A P c) ((P.family Z A).donorAncestors r.1) hm
  have wholeInvoice := rejoin_tagged_debits (List.finRange K)
    (fun i=>((P.family Z A).row i).core.payment (fun _=>true)) (fun i=>((P.family Z A).row i).earlier.bill) d
    (fun i=>(f i).placed.payment (fun _=>true)) (fun i _=>(f i).original)
  have invoice : paid.Perm (A.peelPaid++(List.finRange K).flatMap
      (fun i=>(f i).placed.payment (fun _=>true)++((P.family Z A).row i).earlier.bill)) := by
    have h₀ := ((P.family_invoice Z A).append_right _).trans
      (deltaPerm.symm.append_left _)
    have h₁ := wholeInvoice.append_left A.peelPaid
    exact bill.trans (h₀.trans (by
      simpa only [NativeSelectedInput.primitive,PrimitiveBill.fromDate,PrimitiveBill.all,List.append_assoc] using h₁))
  have merged : paid.Perm (A.last++P.spreadCut++(P.spreadCore++done.flatMap (fun j=>j.2.deltas))) := by
    simpa only [List.append_assoc] using bill.trans (P.afterSplit.append_right _)
  have degrees (e) (h : e∈P.spreadCore++done.flatMap (fun j=>j.2.deltas)) : e.low∈W∨e.high∈W :=
    (List.mem_append.mp h).elim (P.coreTouchesW e) (newW e)
  have fresh : (cliqueZone A.U).edges⊆(debitForest Z.hostGraph (Z.internalDebits++paid)).edges := by
    intro e em
    have on := clique_iff_onPanel.mp em
    have old := mem_debitForest.mp (A.selectedFresh em)
    refine mem_debitForest.mpr ⟨old.1,?_⟩
    intro fail
    have named := (merged.append_left Z.internalDebits).mem_iff.mp fail
    have separateW (x) (hx : x∈A.U) : x∉W := fun hw =>
      (List.nodup_append.mp Z.exception_separate).2.2 x
        (List.mem_append_left _ (A.peel.remain hx)) x hw rfl
    have separateP (x) (hx : x∈A.U) : x∉Z.exceptionPassive := fun hp =>
      (List.nodup_append.mp (List.nodup_append.mp Z.exception_separate).1).2.2 x
        (A.peel.remain hx) x hp rfl
    rw [show Z.internalDebits++(A.last++P.spreadCut++(P.spreadCore++done.flatMap (fun j=>j.2.deltas))) =
          (Z.internalDebits++A.last)++P.spreadCut++(P.spreadCore++done.flatMap (fun j=>j.2.deltas)) from by simp [List.append_assoc]] at named
    rcases List.mem_append.mp named with before|after
    · rcases List.mem_append.mp before with earlier|extra
      · exact old.2 earlier
      · have geo : onPanel Z.exceptionAndPassive e :=
          ⟨List.mem_append_left _ (A.peel.remain on.1),List.mem_append_left _ (A.peel.remain on.2)⟩
        have hit := ((P.cutExact e geo).mp extra).2
        obtain ⟨x,hp,ex⟩ := hit
        exact ex.elim (fun h=>separateP _ on.1 (h.symm ▸ hp)) (fun h=>separateP _ on.2 (h.symm ▸ hp))
    · exact (degrees e after).elim (separateW _ on.1) (separateW _ on.2)
  have fullW : ((List.finRange K).flatMap (fun i=>tipCharge (f i).placed W)).Perm
      (done.flatMap (fun j=>tipCharge j.2.placed W)) := by
    simpa only [List.flatMap_def,List.map_map,Function.comp_def] using
      (perm.map (fun j=>tipCharge j.2.placed W)).flatten
  have fullQ : ((List.finRange K).flatMap (fun i=>tipCharge (f i).placed Q)).Perm
      (done.flatMap (fun j=>tipCharge j.2.placed Q)) := by
    simpa only [List.flatMap_def,List.map_map,Function.comp_def] using
      (perm.map (fun j=>tipCharge j.2.placed Q)).flatten
  refine ⟨⟨fun i=>(HeavyDateRoster.jobs Z (Z.selectedRoster A P c) cells i).fullLive,fun i=>(f i).placed,
    fun i=>(f i).cover,fun i=>(f i).kept,(P.family Z A).passiveHeads,?_,?_,fun i=>(f i).selected,
    P.aux_bill_off_donors Z A,paid,P.spreadCut,P.spreadCore++done.flatMap (fun j=>j.2.deltas),run,merged,P.cutExact,
    (fun e em=>.inl (degrees e em)),invoice,fresh,bound,?_,?_⟩,f,seen,fun _=>rfl,fun _ _=>rfl⟩
  · intro i u um no
    rcases List.mem_append.mp ((f i).newScope u um no) with h|h
    · intro p
      exact (List.nodup_append.mp (List.nodup_append.mp Z.exception_separate).1).2.2
        _ (A.peel.remain h) _ p rfl
    · intro p
      exact (List.nodup_append.mp Z.exception_separate).2.2 _ (List.mem_append_right _ p) _ h rfl
  · intro i u um
    by_cases old : u∈((P.family Z A).row i).old
    · exact ((f i).kept u old).symm ▸ Z.oldFrames_scope A P i u old
    · exact (List.mem_append.mp ((f i).newScope u um old)).elim
        (fun h=>List.mem_append_left _ (List.mem_append_right _ h)) (List.mem_append_right _)
  · intro x hx
    rw [DonorMeters.forestLoad_perm fullW]
    exact tipsW x hx
  · intro x hx
    rw [DonorMeters.forestLoad_perm fullQ]
    exact tipsQ x hx

end BHPT.SmallCore.Regular.Layout
