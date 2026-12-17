module
public import BHPT.SmallCoreSelectedRouteLedgers

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected ExceptionalSpread ExceptionalCyclic DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
    {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
    (A : Z.NativeAuxTape)

structure SelectedStamp (x : Fin (m+1+p)) (hx : x∈A.U) (bill : PrimitiveBill (m+1+p)) where
  input : NativeSelectedInput (m:=A.U.length) (A.M.original x hx) Z.hostGraph
  named : input.primitive=bill
  passive : ∀ u∈input.earlier.tips,input.earlier.paidAt.image u∈Z.exceptionPassive
  donor : ∀ u∈input.date.donors,input.core.image u∈Z.restLabels
  aux : ∀ u∈input.date.aux,input.core.image u∈A.U++Z.exceptionPassive
  visible : input.date.VisibleAux (AuxiliaryJ+3)

namespace SingleHistory
theorem stamp_primitive {L : List (Fin (m+1+p))} {E : List (Edge (m+1+p))}
    (S : Z.SingleHistory A.M L E) (entry : Fin (m+1+p)×PrimitiveBill (m+1+p))
    (mem : entry∈S.originalBills Z A.M) (hU : entry.1∈A.U) :
    Nonempty (Z.SelectedStamp A entry.1 hU entry.2) := by
  induction S with
  | nil => exact False.elim (List.not_mem_nil mem)
  | add hx star kept root src nd away lo hi rest ih =>
    rcases List.mem_cons.mp mem with h|h
    · subst entry
      let front := A.M.single_front hx star kept root src nd away
      let date := front.original_date Z.hostGraph
      have sep := Z.exception_separate
      have apart : star.embed.image star.root∉Z.exceptionPassive := by
        rw [star.placed]
        exact fun h => (List.nodup_append.mp (List.nodup_append.mp sep).1).2.2
          _ (A.peel.remain hU) _ h rfl
      let snap : AuxSnapshot (front.seed Z.hostGraph) := AuxSnapshot.of_single star
        (fun h=>apart (by rw [star.placed]; exact h))
      have owner : ∀ t∈snap.tips,∃ u∈date.aux,t∈withheldLeaves _ u :=
        fun _ h=>⟨star.root,List.mem_cons_self,star.original h⟩
      have support : (date.selected++date.aux)⊆(A.M.original _ hU).roster :=
        fun _ h=> (List.mem_append.mp h).elim (fun a=>src a) (fun a=>(List.eq_of_mem_singleton a).symm ▸ root)
      let row : NativeSelectedInput (m:=A.U.length) (A.M.original _ hU) Z.hostGraph :=
        ⟨front.fixed,front.seed _,date,snap,owner,support,lo,hi⟩
      have emptyCore : (front.seed Z.hostGraph).payment (fun _=>true)=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro e hm
        obtain ⟨src,_,_⟩ := List.mem_map.mp hm
        have x := PartialEmbedding.mem_ownedSource.mp src.property
        exact src.val.low_ne_high ((List.eq_of_mem_singleton x.2.1).trans
          (List.eq_of_mem_singleton x.2.2.1).symm)
      refine ⟨⟨row,?_,fun u hu=>star.tip_image u hu,fun u hu=>False.elim (List.not_mem_nil hu),?_,?_⟩⟩
      · change PrimitiveBill.mk ((front.seed Z.hostGraph).payment (fun _=>true)) star.paid
          [(star.embed.image star.root,tipCount _ star.root)] [] [] [] [] []=_
        rw [emptyCore]
      · intro u hu
        have hu' : u=star.root := List.eq_of_mem_singleton hu
        apply List.mem_append_left
        change star.embed.image u∈A.U
        rw [hu',star.placed]
        exact hU
      · exact date.visible_aux_mono (date.visible_aux_of_small 1 (Nat.le_refl _)) (by decide +kernel)
    · exact ih h

end SingleHistory

namespace CyclicMenuReceipt
variable {E : List (Edge (m+1+p))} {jp : 0<AuxiliaryJ}
    (C : Z.CyclicMenuReceipt A.M E jp)

theorem stamp_primitive (i : Fin (cyclicSize A.M)) (hU : cyclicAddress A.M i∈A.U) :
    Nonempty (Z.SelectedStamp A (cyclicAddress A.M i) hU (C.cyclicPrimitive Z A i)) := by
  let front := C.seeds i
  let date := front.original_date Z.hostGraph
  have live (j : Fin AuxiliaryJ) : C.site i j∈front.fixed := by
    change C.site i j∈(C.seeds i).fixed
    rw [C.listed]
    exact List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩
  let snap := AuxSnapshot.of_cyclic (C.cut.guest i) live
  have support : (date.selected++date.aux)⊆(A.M.original (cyclicAddress A.M i) hU).roster :=
    fun _ h=>C.source i hU (List.perm_append_comm.mem_iff.mp h)
  let row : NativeSelectedInput (m:=A.U.length) (A.M.original _ hU) Z.hostGraph :=
    ⟨front.fixed,front.seed _,date,snap,snap.leaves,support,C.lower i,C.upper i⟩
  have emptyCore : (front.seed Z.hostGraph).payment (fun _=>true)=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e hm
    obtain ⟨old,_,_⟩ := List.mem_map.mp hm
    have x := PartialEmbedding.mem_ownedSource.mp old.property
    exact front.independent old.val.low (List.mem_append_left _ x.2.1) old.val.high
      (List.mem_append_left _ x.2.2.1) ⟨old.val,x.1,.inl ⟨rfl,rfl⟩⟩
  refine ⟨⟨row,?_,AuxSnapshot.of_cyclic_tip_host _ live Z.cyclicHead_mem,
    fun u hu=>False.elim (List.not_mem_nil hu),?_,?_⟩⟩
  · change PrimitiveBill.mk ((front.seed Z.hostGraph).payment (fun _=>true)) (C.cut.guest i).paid _ [] [] [] [] []=_
    rw [emptyCore]
    rfl
  · intro u uu
    change u∈(C.seeds i).fixed at uu
    rw [C.listed] at uu
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp uu
    apply List.mem_append_left
    change (C.seeds i).image (C.site i j)∈A.U
    rw [C.placed]
    exact ((A.M.in_group _ .cyclic).mp (List.get_mem _ _)).1
  · apply date.visible_aux_of_small
    change (C.seeds i).fixed.length≤AuxiliaryJ+3
    rw [C.listed,List.length_map,List.length_finRange]
    exact Nat.le_add_right _ _

end CyclicMenuReceipt

namespace SelectedPaidSpread
variable (Y : Z.SelectedPaidSpread A)

theorem stamp_primitive (i : Fin (List.length (spreadLabels Z A))) (hU : (spreadLabels Z A).get i∈A.U) :
    Nonempty (Z.SelectedStamp A ((spreadLabels Z A).get i) hU (Y.spreadPrimitive Z A i)) := by
  let S := Y.program
  let P := Y.actual.panel
  let L := Y.actual.layers
  let p0 := S.positive
  let C := Y.actual.cut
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
  let row : NativeSelectedInput (m:=A.U.length) (A.M.original x hU) Z.hostGraph :=
    ⟨liveIDs Z A S i,P.f i,date,snap,spend,support,J.chosenWeight.1,
      Nat.le_trans J.chosenWeight.2 (Nat.le_of_eq (Nat.add_assoc _ _ _))⟩
  refine ⟨⟨row,rfl,AuxSnapshot.of_cyclic_tip_host (C.guest i) live Z.cyclicHead_mem,?_,?_,?_⟩⟩
  · intro u um
    have ds : u∈Hall.without ((S.timeline x hx).lead++(S.timeline x hx).middle) (J.sample++J.extra) := um
    have h := Hall.mem_without.mp ds
    exact P.donor i u ((full_live_perm Z A S hx).mem_iff.mpr h.1)
      (fun hm=>h.2 ((both_sites_perm Z A S hx).mem_iff.mp hm))
  · intro u um
    have inside : (P.f i).image u∈spreadLabels Z A :=
      P.center i u ((both_sites_perm Z A S hx).mem_iff.mpr um)
    exact List.mem_append_left _ (((A.M.in_group _ .spread).mp inside).1)
  · exact date.visible_aux_mono ((S.timeline x hx).heavy_date_visible (P.f i) J.distinct ind) (by decide +kernel)

end SelectedPaidSpread


namespace LargePanelReceipt
variable (P : Z.LargePanelReceipt A.M)
theorem stamp_primitive (a : LargeStock.DatedJob Z (A:=Z.exceptionalFamily) (b:=coreBudget n R)
    (K:=10^50) (q:=A.U.length+Z.exceptionPassive.length) (z:=A.U.length) Z.exceptionPassive Z.restLabels)
    (am : a∈P.executed.dates) (hU : a.job.id∈A.U) (origin : P.OriginalSources Z) :
    Nonempty (Z.SelectedStamp A a.job.id hU (guardPrimitive Z A a)) := by
  have roster : a.job∈P.roster :=
    P.executed.date_jobs Z ▸ List.mem_map.mpr ⟨a,am,rfl⟩
  obtain ⟨aU,chosen⟩ := origin a.job roster
  let X := a.job.source
  let core := a.receipt.core.overComplete
  let date := X.heavy_date core
  let snap := AuxSnapshot.of_original a.receipt.original a.receipt.keep
  have support : (date.selected++date.aux)⊆a.job.eligible.roster := by
    intro u hm
    apply X.source
    change u∈X.selected++(X.fixed++X.main.centers) at hm
    exact (show u∈X.fixed++(X.main.centers++X.selected) from
      by simpa only [List.append_assoc] using (List.perm_append_comm.mem_iff.mp hm :
        u∈(X.fixed++X.main.centers)++X.selected))
  have auxLegal (t : Fin (Z.exceptionalFamily a.job.id).order) (tm : t∈snap.tips) :
      ∃ u∈date.aux,t∈withheldLeaves (Z.exceptionalFamily a.job.id).graph u := by
    change t∈a.receipt.extra at tm
    rw [a.receipt.original.extraExact] at tm
    obtain ⟨row,rm,rfl⟩ := List.mem_map.mp tm
    have own := a.receipt.original.owner row rm
    have arc : (a.receipt.core.image row.1.1,row.2)∈a.receipt.arcs := by
      rw [a.receipt.original.orientation,directed]
      exact List.mem_map.mpr ⟨row,rm,rfl⟩
    have spent : (a.receipt.core.image row.1.1,row.2)∈P.last.cut.arcs := by
      rw [P.executed.arcs_split,←P.executed.date_arcs]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,am,arc⟩)
    have tail := P.last.cut.tails _ spent
    have nonDonor : a.receipt.core.image row.1.1∉Z.restLabels := by
      intro rest
      have bad := P.rates.outsideW _ rest
      exact bad (by simpa using tail)
    exact ⟨row.1.1,(X.main_or_donor _ own.1).resolve_right
      (fun h=>nonDonor (a.receipt.donorPlaced _ h)),own.2.1⟩
  have timed : ∀ u∈date.donors,core.image u∈Z.restLabels := by
    intro u um
    have h := Hall.mem_without.mp um
    exact a.receipt.donorPlaced u ((X.main_or_donor u h.1).resolve_left h.2)
  let row : NativeSelectedInput (m:=A.U.length) a.job.eligible Z.hostGraph :=
    ⟨_,core,date,snap,auxLegal,support,X.selectedWeight.1,X.selectedWeight.2⟩
  have castRow : ∃ R : NativeSelectedInput (m:=A.U.length) a.job.eligible Z.hostGraph,
      R.primitive=guardPrimitive Z A a ∧
      (∀ u∈R.earlier.tips,R.earlier.paidAt.image u∈Z.exceptionPassive) ∧
      (∀ u∈R.date.donors,R.core.image u∈Z.restLabels) ∧
      (∀ u∈R.date.aux,R.core.image u∈A.U++Z.exceptionPassive) ∧
      R.date.VisibleAux (AuxiliaryJ+3) := by
    refine ⟨row,rfl,a.receipt.headPlaced,timed,?_,date.visible_aux_mono (X.heavy_date_visible core) (by decide +kernel)⟩
    intro u hu
    change u∈X.fixed++X.main.centers at hu
    have book : a.job.guards∈LargeGuest.pairs P.roster := List.mem_map.mpr ⟨a.job,roster,rfl⟩
    have inGuards (v : Fin (m+1+p)) (h : v∈[a.job.guards.1,a.job.guards.2]) : v∈Z.exceptionPassive :=
      P.first.pairIn (List.mem_flatMap.mpr ⟨a.job.guards,book,h⟩)
    rcases List.mem_append.mp hu with uf|uc
    · change u∈[X.outside,X.main.g₀,X.main.g₁] at uf
      rcases List.mem_cons.mp uf with e|other
      · apply List.mem_append_left
        change a.receipt.core.image u∈A.U
        rw [e,a.receipt.outside]
        exact hU
      · rcases List.mem_cons.mp other with e|last
        · apply List.mem_append_right
          change a.receipt.core.image u∈Z.exceptionPassive
          rw [e,a.receipt.guardPlaced.1]
          exact inGuards _ List.mem_cons_self
        · apply List.mem_append_right
          change a.receipt.core.image u∈Z.exceptionPassive
          rw [List.eq_of_mem_singleton last,a.receipt.guardPlaced.2]
          exact inGuards _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact List.mem_append_right _ (a.receipt.centerPlaced u uc)
  rw [chosen] at castRow
  obtain ⟨V,exactBill,h,d,v,g⟩ := castRow
  exact ⟨⟨V,exactBill,h,d,v,g⟩⟩

end LargePanelReceipt

end BHPT.SmallCore.Regular.Layout
