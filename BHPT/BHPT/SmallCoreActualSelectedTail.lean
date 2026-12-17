module
public import BHPT.SmallCoreActualLargeFinish
public import BHPT.SmallCoreNativeDonorFence

@[expose] public section

namespace BHPT.SmallCore.MultiLeaf
theorem Frame.waitAt_mono {T : Tree} {H J : Graph w}
    (P : Frame T H) (Q : Frame T J) (sub : P.live⊆Q.live)
    (keep : ∀ u∈P.live,Q.placed.image u=P.placed.image u) (y : Fin w) :
    Q.waitAt y≤P.waitAt y := by
  unfold Frame.waitAt
  have nd : (Q.pending.filter (fun u => decide (Q.placed.image (Q.parent u)=y))).Nodup := Q.pendingND.filter _
  apply nd.length_le_of_subset
  intro t h
  obtain ⟨tm,eq⟩ := List.mem_filter.mp h
  have pend : t∈P.pending := (P.cover t).resolve_left (fun h => Q.separate t (sub h) tm)
  have pa := P.onlyParent t pend (Q.parent t) (Q.parentEdge t tm)
  exact List.mem_filter.mpr ⟨pend,decide_eq_true (by
    have e : Q.placed.image (Q.parent t)=y := of_decide_eq_true eq
    rw [pa,keep _ (P.parentLive t pend)] at e
    exact e)⟩
end BHPT.SmallCore.MultiLeaf

namespace BHPT.SmallCore.Regular.Layout
open Assisted MultiLeaf ExceptionalSelected PartialEmbedding
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n p : Nat}
  {β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n Paper.R Paper.δ β p qual)
  (A : Z.NativeAuxTape)

local notation "N" => (m+1+p)
local notation "W" => Z.restLabels
local notation "K" => A.U.length
local notation "V" => ((Z.exceptionPassive++A.U)++Z.restLabels)
local notation "J" => (fun i : Fin K => Z.exceptionalFamily (A.U.get i))

/-- The actual selected-clique Hall payment completes the single paid
tape. All original frame bills, exact residual slices, and donor
forecasts use the same physical history. -/
theorem make_paid_large_tape {k : Nat}
    {Q : Frames J Z.hostGraph} {S : SelectedSites Q A.U.get} {cell : Fin K→Fin 3}
    {paid spreadPaid corePaid : List (Edge N)}
    (nonempty : A.U≠[])
    (M : MeasuredSelected S.graph (fun i=>(Q i).placed) A.U.get cell)
    (stock : (cliqueZone A.U).edges⊆(debitForest Z.hostGraph (Z.internalDebits++paid)).edges)
    (large : ∀ i,2≤(Z.exceptionalFamily (A.U.get i)).size)
    (covers : ∀ i,(Z.exceptionalFamily (A.U.get i)).coreLabels⊆(Q i).live)
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits paid)
    (split : paid.Perm (A.last++spreadPaid++corePaid))
    (spreadExact : ∀ e,onPanel Z.exceptionAndPassive e →
      (e∈spreadPaid ↔ crossHits (Z.actualSpreadLabels A) Z.exceptionPassive e))
    (coreScope : ∀ e∈corePaid,(e.low∈W ∨ e.high∈W) ∨
      (e.low∉Z.exceptionPassive ∧ e.high∉Z.exceptionPassive))
    (invoice : paid.Perm (A.peelPaid++(List.finRange K).flatMap (fun i=>(Q i).placed.payment (fun _=>true))))
    (loc : ∀ i u,u∈(Q i).live→(Q i).placed.image u∈V) (fence : ∀ i,(Q i).placed.DonorCoreFence W)
    (degree : ∀ y∈W,(targetsInto (Z.internalDebits++paid) W y).length≤
      (List.length W)/6+coreBudget n Paper.R+width n Paper.R)
    (waitW : ∀ y∈W,mass (List.finRange K) (fun i=>(Q i).waitAt y)≤Paper.actualOldSlack n+k/2)
    (waitOther : ∀ y∈Z.exceptionPassive++A.U,mass (List.finRange K) (fun i=>(Q i).waitAt y)≤k) :
    Nonempty (Z.PaidLargeTape A k) := by
  have Udistinct : A.U.Nodup := (List.nodup_append.mp (List.nodup_append.mp Z.exception_separate).1).1.sublist
    A.peel.remain_sublist_native
  have inject : ∀ ⦃a b : Fin K⦄, A.U.get a=A.U.get b → a=b := fun _ _ h =>
    Fin.ext ((List.Nodup.getElem_inj Udistinct).mp h)
  have fresh (x y : Fin K) (xy : x≠y) :
      (debitForest Z.hostGraph (Z.internalDebits++paid)).Adj (A.U.get x) (A.U.get y) := by
    have ne : A.U.get x≠A.U.get y := fun h => xy (inject h)
    let e := Edge.ofDistinct (A.U.get x) (A.U.get y) ne
    have support : onPanel A.U e := by
      unfold e Edge.ofDistinct
      split <;> exact ⟨List.get_mem _ _,List.get_mem _ _⟩
    have em : e∈(debitForest Z.hostGraph (Z.internalDebits++paid)).edges :=
      stock (clique_iff_onPanel.mpr support)
    have ex : endpoint e (A.U.get x) := ofDistinct_incident ne
    have ey : endpoint e (A.U.get y) := by rw [←other_ofDistinct ne]; exact other_is_endpoint _ _
    exact edge_from_both _ em ex ey ne
  have clear (i) (e) (em : e∈(Q i).placed.payment (fun _=>true)) :
      e∉(debitForest Z.hostGraph (Z.internalDebits++paid)).edges := by
    intro taken
    exact (mem_debitForest.mp taken).2
      (List.mem_append_right _ (invoice.mem_iff.mpr
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,em⟩))))
  obtain ⟨P⟩ := S.finish_frames (A:=debitForest Z.hostGraph (Z.internalDebits++paid)) inject
    (List.length_pos_iff.mpr nonempty) M fresh
    (fun _ hm => (mem_debitForest.mp hm).1) clear large covers
  obtain ⟨next,⟨nextRun⟩,move,full,pays,names,actual⟩ :=
    Z.pay_named_selected A.U P run invoice A.peel.remain loc
  have split' : next.Perm (A.last++spreadPaid++P.paid++corePaid) := by
    refine move.trans ((split.append_right P.paid).trans ?_)
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁:=corePaid) (l₂:=P.paid)).append_left (A.last++spreadPaid)
  have fence' := Z.selected_dates_donor_fence A.U P A.peel.remain fence
  have room : ∀ y,mass (Z.selectedDates A.U P.next) (fun f => f.2.waitAt y)≤
      mass (List.finRange K) (fun i=>(Q i).waitAt y) := by
    intro y
    unfold selectedDates mass
    rw [List.map_map]
    exact DegreeLedger.sum_map_le _ _ _ (fun i _ => (Q i).waitAt_mono (P.next i)
      (fun _ h => (P.live_exact i).symm ▸ List.mem_append_left _ h) (P.keep i) y)
  have degree' (y) (yw : y∈W) :
      (targetsInto (Z.internalDebits++next) W y).length≤
        (List.length W)/6+coreBudget n Paper.R+width n Paper.R := by
    have perm := move.append_left Z.internalDebits
    rw [←List.append_assoc] at perm
    have lengths := (targets_into_perm perm W y).length_eq
    have off : targetsInto P.paid W y=[] := by
      apply targets_into_empty P.paid W y yw
      intro e em h
      have both := (pays e).mp em
      have disj := (List.nodup_append.mp Z.exception_separate).2.2
      exact disj e.low (List.mem_append_left _ (A.peel.remain both.1)) e.low h.1 rfl
    rw [lengths,target_into_append,off,List.append_nil]
    exact degree y yw
  exact ⟨⟨next,spreadPaid,P.paid,corePaid,nextRun,split',spreadExact,pays,coreScope,
    Z.selectedDates A.U P.next,List.Perm.of_eq names,full,actual,fence',degree',
    fun y h=>Nat.le_trans (room y) (waitW y h),fun y h=>Nat.le_trans (room y) (waitOther y h)⟩⟩

end BHPT.SmallCore.Regular.Layout
