module
public import BHPT.SmallCoreSelectedDirectInputs
public import BHPT.SmallCoreSpreadIntegral
public import BHPT.SmallCoreExceptionalSpreadProgram
public import BHPT.SmallCoreExceptionalSpreadFirst
public import BHPT.SmallCoreSpreadDesk
public import BHPT.SmallCoreSpreadMarch

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSpread ExceptionalSelected ExceptionalCyclic DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
  (A : Z.NativeAuxTape) (S : Z.NativeSpreadProgram A) (P : Z.SpreadPanel A S)

local notation "Ix" => Fin (List.length (spreadLabels Z A))
local notation "Dcut" => (debitForest Z.hostGraph (Z.internalDebits++A.last))

theorem SpreadPanel.native_selected_input
    {RHost : Graph (m+1+p)} (L : PaidLayers (P.copies Z A S) p) (p0 : 0<p)
    (C : NativeSpreadCut (A:=RHost) (P.tape Z A S) L (cyclicHead (m:=m)) p0)
    (i : Ix) (hU : (spreadLabels Z A).get i∈A.U) :
    ∃ Q : NativeSelectedInput (m:=A.U.length) (A.M.original ((spreadLabels Z A).get i) hU) Z.hostGraph,
      Q.earlier.bill=(C.guest i).paid ∧
      (∀ u∈Q.earlier.tips,Q.earlier.paidAt.image u∈Z.exceptionPassive) ∧
      (∀ u∈Q.date.donors,Q.core.image u∈Z.restLabels) ∧ Q.date.VisibleAux 1 := by
  let x := (spreadLabels Z A).get i
  let hx : x∈spreadLabels Z A := List.get_mem _ _
  let J := S.source x hx
  let U := A.M.original x hU
  have ind : ∀ u∈J.sample++J.extra++J.chosen,∀ v∈J.sample++J.extra++J.chosen,
      ¬(Z.exceptionalFamily x).graph.Adj u v :=
    fun u h v k=>U.independent u (J.support h) v (J.support k)
  let date := (S.timeline x hx).heavy_date (P.f i) J.distinct ind
  have live (j : Fin p) : paidCenter (P.tape Z A S) L i j∈liveIDs Z A S i :=
    (P.tape Z A S).ownerLive i _
  let snap := AuxSnapshot.of_cyclic (C.guest i) live
  have actualAux : ∀ j : Fin p,paidCenter (P.tape Z A S) L i j∈date.aux := by
    intro j
    let t := physicalCopy L i j
    let row := auxAt (live:=liveIDs Z A S) (siteIDs Z A S) t.val
    have id : row.1=i := t.property
    have h : row.2.1∈siteIDs Z A S row.1 :=
      (aux_at_spec (live:=liveIDs Z A S) (siteIDs Z A S) t.val).1
    have inside : paidCenter (P.tape Z A S) L i j∈siteIDs Z A S i := by
      change ((id ▸ row.2) : _×_).1∈siteIDs Z A S i
      exact (Eq.rec (motive:=fun k id=>((id ▸ row.2) : _×_).1∈siteIDs Z A S k) h id)
    exact (both_sites_perm Z A S hx).mem_iff.mp inside
  have spend : ∀ u∈snap.tips,∃ v∈date.aux,u∈withheldLeaves (Z.exceptionalFamily x).graph v := by
    intro u h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact ⟨paidCenter (P.tape Z A S) L i (phase p0 j),actualAux _,(C.guest i).parent j⟩
  have support : (date.selected++date.aux)⊆U.roster := by
    intro u hm
    exact J.support (List.perm_append_comm.mem_iff.mp hm)
  refine ⟨⟨liveIDs Z A S i,P.f i,date,snap,spend,support,J.chosenWeight.1,(Nat.le_trans J.chosenWeight.2 (Nat.le_of_eq (Nat.add_assoc _ _ _)))⟩,
    rfl,AuxSnapshot.of_cyclic_tip_host (C.guest i) live Z.cyclicHead_mem,?_,(S.timeline x hx).heavy_date_visible (P.f i) J.distinct ind⟩
  intro u um
  have ds : u∈Hall.without ((S.timeline x hx).lead++(S.timeline x hx).middle) (J.sample++J.extra) := um
  have h := Hall.mem_without.mp ds
  exact P.donor i u ((full_live_perm Z A S hx).mem_iff.mpr h.1)
    (fun hm=>h.2 ((both_sites_perm Z A S hx).mem_iff.mp hm))

end BHPT.SmallCore.Regular.Layout
