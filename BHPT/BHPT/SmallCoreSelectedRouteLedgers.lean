module
public import BHPT.SmallCoreSelectedGuardLedger
public import BHPT.SmallCoreSpreadActive

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected ExceptionalSpread DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
    {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable (A : Z.NativeAuxTape)
local notation "W" => (Z.restLabels)
local notation "N" => (m+1+p)
local notation "mA" => A.U.length

private theorem mapped_finRange (L : List α) : (List.finRange L.length).map L.get=L := by
  apply List.ext_getElem <;> simp

namespace LargePanelReceipt
variable (P : Z.LargePanelReceipt A.M)
local notation "Dates" => (LargeStock.DatedJob Z (A:=Z.exceptionalFamily) (b:=coreBudget n R)
  (K:=10^50) (q:=mA+Z.exceptionPassive.length) (z:=mA) Z.exceptionPassive W)

/-- Ordered primitive guard bills, reading the recorded core placement
and the immutable original row names of that very guard payment. -/
noncomputable def guardPrimitive (a : Dates) : PrimitiveBill N :=
  let X := a.job.source
  let date := X.heavy_date a.receipt.core.overComplete
  PrimitiveBill.fromDate date (AuxSnapshot.of_original a.receipt.original a.receipt.keep).bill

noncomputable def primitiveLedger := P.executed.dates.map (fun a=>(a.job.id,guardPrimitive Z A a))

theorem primitive_names : (primitiveLedger Z A P).map Prod.fst=A.M.assisted := by
  simpa only [primitiveLedger,List.map_map,Function.comp_def] using P.executed.names.trans P.ids

theorem primitive_invoice (initial : P.first.cut.arcs=[]) :
    ((primitiveLedger Z A P).flatMap fun v=>v.2.all).Perm
      (P.executed.placedCore++P.last.cut.physical.paid) := by
  let rows := P.executed.dates.map (guardPrimitive Z A)
  have merge := (primitive_interleave rows).symm
  simp only [primitiveLedger,rows,List.flatMap_map] at merge ⊢
  have heads : (P.executed.dates.flatMap fun a=>(guardPrimitive Z A a).core)=P.executed.placedCore :=
    P.executed.date_cores
  rw [heads] at merge
  exact merge.trans ((real_guard_invoice Z A P initial).append_left _)

end LargePanelReceipt

namespace CyclicMenuReceipt
variable {E : List (Edge (m+1+p))} {jp : 0<AuxiliaryJ} (C : Z.CyclicMenuReceipt A.M E jp)
local notation "Ix" => Fin (cyclicSize A.M)

noncomputable def cyclicPrimitive (i : Fin (cyclicSize A.M)) : PrimitiveBill N :=
  ⟨[],(C.cut.guest i).paid,
    ((C.seeds i).fixed).map (fun u=>((C.seeds i).image u,tipCount (Z.exceptionalFamily (cyclicAddress A.M i)) u)),[],[],[],[],[]⟩

noncomputable def primitiveLedger :=
  (List.finRange (cyclicSize A.M)).map (fun i=>(cyclicAddress A.M i,cyclicPrimitive Z A C i))

theorem primitive_names : (primitiveLedger Z A C).map Prod.fst=A.M.labelList .cyclic := by
  simpa only [primitiveLedger,List.map_map,Function.comp_def] using mapped_finRange (A.M.labelList .cyclic)

theorem primitive_invoice :
    ((primitiveLedger Z A C).flatMap fun v=>v.2.all)=
      (List.finRange (cyclicSize A.M)).flatMap (fun i=>(C.cut.guest i).paid) := by
  simp only [primitiveLedger,List.flatMap_map,PrimitiveBill.all,cyclicPrimitive,List.nil_append]

end CyclicMenuReceipt

namespace SelectedPaidSpread
variable (Y : Z.SelectedPaidSpread A)
local notation "Ix" => Fin (List.length (spreadLabels Z A))

noncomputable def spreadPrimitive (i : Fin (List.length (spreadLabels Z A))) : PrimitiveBill N :=
  let x := (spreadLabels Z A).get i
  let h : x∈spreadLabels Z A := List.get_mem _ _
  let S := Y.program.source x h
  let M := Y.program.timeline x h
  let hx : x∈A.U := ((A.M.in_group _ .spread).mp h).1
  have ind : ∀ u∈S.sample++S.extra++S.chosen,∀ v∈S.sample++S.extra++S.chosen,
      ¬(Z.exceptionalFamily x).graph.Adj u v :=
    fun u hu v hv => (A.M.original x hx).independent u (S.support hu) v (S.support hv)
  PrimitiveBill.fromDate (M.heavy_date (Y.actual.panel.f i) S.distinct ind) (Y.actual.cut.guest i).paid

noncomputable def primitiveLedger :=
  (List.finRange (spreadLabels Z A).length).map (fun i=>((spreadLabels Z A).get i,spreadPrimitive Z A Y i))

theorem primitive_names : (primitiveLedger Z A Y).map Prod.fst=spreadLabels Z A := by
  simpa only [primitiveLedger,List.map_map,Function.comp_def] using mapped_finRange (spreadLabels Z A)

theorem primitive_invoice :
    ((primitiveLedger Z A Y).flatMap fun v=>v.2.all).Perm
      (Y.actual.panel.coreDelta Z A Y.program++Y.paid Z A) := by
  let rows := (List.finRange (spreadLabels Z A).length).map (spreadPrimitive Z A Y)
  have merge := (primitive_interleave rows).symm
  simpa only [primitiveLedger,rows,List.flatMap_map,Function.comp_def,
    spreadPrimitive,PrimitiveBill.fromDate,SpreadPanel.coreDelta,SpreadPanel.ordered,SpreadRow.paid,SpreadPanel.row,SelectedPaidSpread.paid]
      using merge

end SelectedPaidSpread
end BHPT.SmallCore.Regular.Layout
