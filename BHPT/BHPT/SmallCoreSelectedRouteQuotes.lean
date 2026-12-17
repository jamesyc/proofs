module
public import BHPT.SmallCoreSelectedDonorTransfer
public import BHPT.SmallCoreAssistedDatedBookJoin
public import BHPT.SmallCoreSpreadForecast
public import BHPT.SmallCoreExceptionalTipCharge
public import BHPT.SmallCoreSpreadSelectedStock

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected ExceptionalSpread DiffuseOwner SpreadMarch
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
    {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
    (A : Z.NativeAuxTape)
local notation "W" => (Z.restLabels)
local notation "Dates" => (LargeStock.DatedJob Z (A:=Z.exceptionalFamily) (b:=coreBudget n R)
  (K:=10^50) (q:=A.U.length+Z.exceptionPassive.length) (z:=A.U.length) Z.exceptionPassive W)

private theorem flatMap_eq_perm {α β : Type} {f g : α→List β} (L : List α)
    (h : ∀ x∈L,(f x).Perm (g x)) : (L.flatMap f).Perm (L.flatMap g) := by
  induction L with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (h x List.mem_cons_self).append (ih (fun y hy=>h y (List.mem_cons_of_mem _ hy)))

noncomputable def spreadQuote (r : Fin (m+1+p)×PrimitiveBill (m+1+p)) :=
  if r.1∈Z.actualSpreadLabels A then r.2.auxiliaryChildren
  else r.2.auxiliaryChildren.map (fun x=>(x.1,0))

namespace LargePanelReceipt
theorem prepay_from_date (P : Z.LargePanelReceipt A.M) (a : Dates) (am : a∈P.executed.dates)
    (hU : a.job.id∈A.U) (c : Fin (Z.exceptionalFamily a.job.id).order→Nat) :
    (prepay a.receipt.core W c).Perm
      ((a.job.source.heavy_date a.receipt.core.overComplete).donors.map
        (fun u=>(a.receipt.core.image u,c u))) := by
  let X := a.job.source
  let f := a.receipt.core.overComplete
  let d := X.heavy_date f
  have roster : a.job∈P.roster :=
    P.executed.date_jobs Z ▸ List.mem_map.mpr ⟨a,am,rfl⟩
  refine original_prepay d W ?_ ?_ c
  · intro u hu
    have h := Hall.mem_without.mp hu
    exact a.receipt.donorPlaced u ((X.main_or_donor u h.1).resolve_left h.2)
  · intro u hu
    apply panel_off_donors Z A
    change u∈X.fixed++X.main.centers at hu
    have book : a.job.guards∈LargeGuest.pairs P.roster := List.mem_map.mpr ⟨a.job,roster,rfl⟩
    have inGuards (v : Fin (m+1+p)) (h : v∈[a.job.guards.1,a.job.guards.2]) : v∈Z.exceptionPassive :=
      P.first.pairIn (List.mem_flatMap.mpr ⟨a.job.guards,book,h⟩)
    change a.receipt.core.image u∈A.U++Z.exceptionPassive
    rcases List.mem_append.mp hu with uf|uc
    · change u∈[X.outside,X.main.g₀,X.main.g₁] at uf
      rcases List.mem_cons.mp uf with e|other
      · rw [e,a.receipt.outside]
        exact List.mem_append_left _ hU
      · rcases List.mem_cons.mp other with e|last
        · rw [e,a.receipt.guardPlaced.1]
          exact List.mem_append_right _ (inGuards _ List.mem_cons_self)
        · rw [List.eq_of_mem_singleton last,a.receipt.guardPlaced.2]
          exact List.mem_append_right _ (inGuards _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact List.mem_append_right _ (a.receipt.centerPlaced u uc)

theorem guard_installed_quotes (P : Z.LargePanelReceipt A.M) (a : Dates) (am : a∈P.executed.dates)
    (hU : a.job.id∈A.U) :
    let b := guardPrimitive Z A a
    let d := a.job.donorBill a.receipt.core W
    b.incidences.Perm d.incidences ∧ b.selectedChildren.Perm d.selectedChildren ∧
      b.coreDegrees.Perm (prepay a.receipt.core W (Z.exceptionalFamily a.job.id).coreGraph.degree) ∧
      b.donor.Perm (prepay a.receipt.core W (tipCount (Z.exceptionalFamily a.job.id))) :=
  ⟨(P.prepay_from_date Z A a am hU _).symm,(P.prepay_from_date Z A a am hU _).symm,
    (P.prepay_from_date Z A a am hU _).symm,(P.prepay_from_date Z A a am hU _).symm⟩

private theorem actual_tip_quote {T : Tree} {w : Nat} {H : Graph w}
    {old : List (Fin T.order)} {f : PartialEmbedding T.graph H old}
    (D : HeavyOriginalDate T H old f) (V : List (Fin w)) :
    (prepay f V (tipCount T)).Perm (tipChargeOn f V) := by
  have ord : (old++D.later).Perm T.coreLabels :=
    (D.oldNames.symm.append_right _).trans D.allCore
  have nd : T.coreLabels.Nodup := (List.nodup_finRange _).filter _
  have oldnd := (List.nodup_append.mp (ord.nodup_iff.mpr nd)).1
  have sub : old⊆T.coreLabels := fun u hu=>ord.mem_iff.mp (List.mem_append_left _ hu)
  have filters : (old.filter (fun u=>decide (f.image u∈V))).Perm
      (T.coreLabels.filter (fun u=>decide (u∈old ∧ f.image u∈V))) := by
    apply (List.perm_ext_iff_of_nodup (oldnd.filter _) (nd.filter _)).mpr
    intro u
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h=>⟨sub h.1,h⟩,And.right⟩
  exact filters.map (fun u=>(f.image u,tipCount T u))

theorem guard_spread_quote (P : Z.LargePanelReceipt A.M) (a : Dates) (am : a∈P.executed.dates)
    (hU : a.job.id∈A.U) :
    (spreadQuote Z A (a.job.id,guardPrimitive Z A a)).Perm (a.job.donorBill a.receipt.core W).spreadChildren := by
  have named := P.executed.names.trans P.ids
  have on : a.job.id∈A.M.assisted := named ▸ List.mem_map.mpr ⟨a,am,rfl⟩
  have off : a.job.id∉Z.actualSpreadLabels A :=
    fun h=>(Z.actual_spread_labels A _).mp h |>.2 on
  have ee (u : Fin (Z.exceptionalFamily a.job.id).order) :
      childFee (Z.exceptionalFamily a.job.id) a.job.source.main.root [] u=0 := by
    simp only [childFee,due,List.not_mem_nil,decide_false]
    rw [List.filter_eq_nil_iff.mpr (fun _ _=>Bool.false_ne_true)]
    rfl
  simp only [spreadQuote,ite_eq_right off,guardPrimitive,PrimitiveBill.fromDate,List.map_map,Function.comp_def]
  change List.Perm _ (prepay a.receipt.core W (childFee _ a.job.source.main.root []))
  rw [show childFee (Z.exceptionalFamily a.job.id) a.job.source.main.root []=(fun _=>0) from funext ee]
  exact (P.prepay_from_date Z A a am hU (fun _=>0)).symm

theorem guard_book_quotes (P : Z.LargePanelReceipt A.M) (origin : P.OriginalSources Z) :
    let L := P.primitiveLedger Z A
    ((L.flatMap (fun x=>x.2.incidences)).Perm P.executed.donorBook.incidences) ∧
    ((L.flatMap (fun x=>x.2.selectedChildren)).Perm P.executed.donorBook.selectedChildren) ∧
    ((L.flatMap (fun x=>x.2.coreDegrees)).Perm P.executed.degreeBook) ∧
    ((L.flatMap (fun x=>x.2.donor)).Perm P.executed.tipBill) ∧
    ((L.flatMap (spreadQuote Z A)).Perm P.executed.donorBook.spreadChildren) := by
  have eq (a : Dates) (am : a∈P.executed.dates) :=
    P.guard_installed_quotes Z A a am (origin a.job (P.executed.date_jobs Z ▸ List.mem_map.mpr ⟨a,am,rfl⟩)).1
  have charges := P.executed.donor_book_from_dates Z
  simp only [primitiveLedger,List.flatMap_map]
  exact ⟨(flatMap_eq_perm _ (fun x h=>(eq x h).1)).trans charges.1,
    (flatMap_eq_perm _ (fun x h=>(eq x h).2.1)).trans charges.2.1,
    (flatMap_eq_perm _ (fun x h=>(eq x h).2.2.1)).trans charges.2.2.2,
    (flatMap_eq_perm _ (fun x h=>(eq x h).2.2.2.trans
      (actual_tip_quote (x.job.source.heavy_date x.receipt.core.overComplete) W))).trans (P.executed.date_tips Z),
    (flatMap_eq_perm _ (fun x h=>P.guard_spread_quote Z A x h
      (origin x.job (P.executed.date_jobs Z ▸ List.mem_map.mpr ⟨x,h,rfl⟩)).1)).trans charges.2.2.1⟩
end LargePanelReceipt

namespace SelectedPaidSpread
theorem prepay_from_spread (Y : Z.SelectedPaidSpread A) (i : Fin (List.length (spreadLabels Z A)))
    (c : Fin (Z.exceptionalFamily ((spreadLabels Z A).get i)).order→Nat) :
    (prepay (Y.actual.cut.guest i).out W c).Perm
      ((Hall.without ((Y.program.timeline ((spreadLabels Z A).get i) (List.get_mem _ _)).lead++
            (Y.program.timeline ((spreadLabels Z A).get i) (List.get_mem _ _)).middle)
          (auxList Z A Y.program (List.get_mem _ _))).map
        (fun u=>((Y.actual.panel.f i).image u,c u))) := by
  let S := Y.program
  let hx : (spreadLabels Z A).get i∈spreadLabels Z A := List.get_mem _ _
  let J := S.source _ hx
  let P := Y.actual.panel
  let f := P.f i
  have xU : (spreadLabels Z A).get i∈A.U := ((A.M.in_group _ .spread).mp hx).1
  have ind : ∀ u∈J.sample++J.extra++J.chosen,∀ v∈J.sample++J.extra++J.chosen,
      ¬(Z.exceptionalFamily ((spreadLabels Z A).get i)).graph.Adj u v :=
    fun u hu v hv=>(A.M.original _ xU).independent u (J.support hu) v (J.support hv)
  let d := (S.timeline _ hx).heavy_date f J.distinct ind
  rw [Y.actual.same_bill Z A S i c]
  refine original_prepay d W ?_ ?_ c
  · intro u um
    have ds : u∈Hall.without ((S.timeline _ hx).lead++(S.timeline _ hx).middle) (J.sample++J.extra) := um
    have h := Hall.mem_without.mp ds
    exact P.donor i u ((full_live_perm Z A S hx).mem_iff.mpr h.1)
      (fun hm=>h.2 ((both_sites_perm Z A S hx).mem_iff.mp hm))
  · intro u um
    apply panel_off_donors Z A
    exact List.mem_append_left _ (((A.M.in_group _ .spread).mp
      (P.center i u ((both_sites_perm Z A S hx).mem_iff.mpr um))).1)

theorem spread_installed_quotes (Y : Z.SelectedPaidSpread A) (i : Fin (List.length (spreadLabels Z A))) :
    let b := Y.spreadPrimitive Z A i
    let m := Y.actual.meterAt Z A Y.program i
    b.incidences.Perm m.incidences ∧ b.selectedChildren.Perm m.selectedChildren ∧
      b.auxiliaryChildren.Perm m.spreadChildren ∧
      b.coreDegrees.Perm (prepay (Y.actual.cut.guest i).out W
        (Z.exceptionalFamily ((spreadLabels Z A).get i)).coreGraph.degree) ∧
      b.donor.Perm (prepay (Y.actual.cut.guest i).out W
        (tipCount (Z.exceptionalFamily ((spreadLabels Z A).get i)))) :=
  ⟨(Y.prepay_from_spread Z A i _).symm,(Y.prepay_from_spread Z A i _).symm,
    (Y.prepay_from_spread Z A i _).symm,(Y.prepay_from_spread Z A i _).symm,
    (Y.prepay_from_spread Z A i _).symm⟩

theorem spread_active_label (live : p≤20*(spreadLabels Z A).length) (i : Fin (List.length (spreadLabels Z A))) :
    (spreadLabels Z A).get i∈Z.actualSpreadLabels A := by
  have h := List.get_mem (spreadLabels Z A) i
  apply (Z.actual_spread_labels A _).mpr
  refine ⟨h,?_⟩
  unfold AuxMenu.assisted
  rw [ite_eq_right (Nat.not_lt.mpr live)]
  rw [List.append_nil]
  intro d
  have c : ∃ z∈A.M.labelList .cyclic,z=(spreadLabels Z A).get i := by
    split at d
    · exact ⟨_,d,rfl⟩
    · exact False.elim (List.not_mem_nil d)
  obtain ⟨z,zm,ze⟩ := c
  rw [ze] at zm
  have f := ((A.M.in_group _ .cyclic).mp zm).2
  have t := ((A.M.in_group _ .spread).mp h).2
  rw [f] at t
  cases t

theorem spread_book_quotes (Y : Z.SelectedPaidSpread A) (live : p≤20*(spreadLabels Z A).length) :
    let L := Y.primitiveLedger Z A
    let M := Y.actual.meters Z A Y.program
    ((L.flatMap (fun x=>x.2.incidences)).Perm M.incidences) ∧
    ((L.flatMap (fun x=>x.2.selectedChildren)).Perm M.selectedChildren) ∧
    ((L.flatMap (spreadQuote Z A)).Perm M.spreadChildren) ∧
    ((L.flatMap (fun x=>x.2.coreDegrees)).Perm (Y.actual.forecast Z A Y.program)) ∧
    ((L.flatMap (fun x=>x.2.donor)).Perm (Y.actual.tipsDue Z A Y.program)) := by
  simp only [primitiveLedger,List.flatMap_map,
    ActiveSpread.meters,ActiveSpread.forecast,ActiveSpread.tipsDue]
  exact ⟨flatMap_eq_perm _ (fun i _=>(Y.spread_installed_quotes Z A i).1),
    flatMap_eq_perm _ (fun i _=>(Y.spread_installed_quotes Z A i).2.1),
    flatMap_eq_perm _ (fun i _=>by
      simpa only [spreadQuote,ite_eq_left (spread_active_label Z A live i)] using
        (Y.spread_installed_quotes Z A i).2.2.1),
    flatMap_eq_perm _ (fun i _=>(Y.spread_installed_quotes Z A i).2.2.2.1),
    flatMap_eq_perm _ (fun i _=>(Y.spread_installed_quotes Z A i).2.2.2.2)⟩
end SelectedPaidSpread
end BHPT.SmallCore.Regular.Layout
