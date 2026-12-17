module
public import BHPT.SmallCoreSelectedStamp
public import BHPT.SmallCoreSelectedSafeAux
public import BHPT.SmallCoreSpreadSelectedStock
public import BHPT.SmallCoreSelectedQuoteBooks

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected ExceptionalSpread DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
    {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
    (A : Z.NativeAuxTape)

local notation "N" => (m+1+p)
variable (B : Z.AuxPrefixBook A.M A.pre A.peelPaid)

private theorem routeNames {guard single cycle spread : List (Fin (m+1+p)×PrimitiveBill (m+1+p))}
    (g : guard.map Prod.fst=A.M.assisted) (s : single.map Prod.fst=A.M.labelList .single)
    (c : cycle.map Prod.fst=if AuxiliaryJ≤cyclicSize A.M then A.M.labelList .cyclic else [])
    (d : spread.map Prod.fst=if p≤20*(spreadLabels Z A).length then A.M.labelList .spread else []) :
    ((guard++single++cycle++spread).map Prod.fst).Perm A.U := by
  classical
  have uND := (List.nodup_append.mp (show (A.U++Z.exceptionPassive).Nodup from (List.nodup_append.mp Z.exception_separate).1.sublist (A.peel.remain_sublist_native.append_right _))).1
  let admit (k : AuxKind) := match k with
    | .single => True
    | .cyclic => AuxiliaryJ≤cyclicSize A.M
    | .spread => p≤20*(spreadLabels Z A).length
  have row (k : AuxKind) (x : Fin N) : x∈A.M.labelList k↔x∈A.U∧A.M.kind x=k := A.M.in_group x k
  have unassisted (x : Fin N) (k : AuxKind) (h : x∈A.U) (ty : A.M.kind x=k) :
      x∈A.M.assisted↔¬admit k := by
    unfold AuxMenu.assisted
    have cy : x∈A.M.labelList .cyclic↔k=.cyclic := by simp only [row,h,true_and,ty]
    have sp : x∈A.M.labelList .spread↔k=.spread := by simp only [row,h,true_and,ty]
    rw [List.mem_append]
    cases k <;> by_cases a : cyclicSize A.M<AuxiliaryJ <;> by_cases b : 20*(spreadLabels Z A).length<p <;>
      simp [admit,cy,sp,a,b,Nat.not_le] at *
  let openRows := A.U.filter (fun x=>decide (admit (A.M.kind x)))
  have basePartition : (A.M.assisted++openRows).Perm A.U := by
    apply (List.perm_ext_iff_of_nodup
      (List.nodup_append.mpr ⟨A.M.assisted_nodup uND,uND.filter _,?_⟩) uND).mpr
    · intro x
      rw [List.mem_append]
      constructor
      · exact fun a=>a.elim (fun h=>A.M.assisted_inside h) (fun a=>(List.mem_filter.mp a).1)
      · intro h
        by_cases hg : admit (A.M.kind x)
        · exact .inr (List.mem_filter.mpr ⟨h,decide_eq_true hg⟩)
        · exact .inl ((unassisted x _ h rfl).mpr hg)
    · intro x xg y yo eq
      subst y
      exact (unassisted x _ (A.M.assisted_inside xg) rfl |>.mp xg)
        (of_decide_eq_true (List.mem_filter.mp yo).2)
  let sl := single.map Prod.fst
  let cl := cycle.map Prod.fst
  let dl := spread.map Prod.fst
  have cyRows (x : Fin N) : x∈cl ↔ x∈A.U∧A.M.kind x=.cyclic∧admit .cyclic := by
    change x∈cycle.map Prod.fst↔_
    rw [c]
    by_cases h : AuxiliaryJ≤cyclicSize A.M <;> simp [h,admit,row]
  have spreadRows (x : Fin N) : x∈dl ↔ x∈A.U∧A.M.kind x=.spread∧admit .spread := by
    change x∈spread.map Prod.fst↔_
    rw [d]
    by_cases h : p≤20*(spreadLabels Z A).length <;> simp [h,admit,row]
  have openPerm : (sl++cl++dl).Perm openRows := by
    have sn : sl.Nodup := by
      change (single.map Prod.fst).Nodup
      rw [s]
      exact uND.filter _
    have cn : cl.Nodup := by
      change (cycle.map Prod.fst).Nodup
      rw [c]
      split <;> first | exact uND.filter _ | simp
    have dn : dl.Nodup := by
      change (spread.map Prod.fst).Nodup
      rw [d]
      split <;> first | exact uND.filter _ | simp
    apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨?_,dn,?_⟩) (uND.filter _)).mpr
    · intro x
      change x∈sl++cl++dl↔x∈A.U.filter _
      have hx : x∈sl ↔ x∈A.U∧A.M.kind x=.single := by
        change x∈single.map Prod.fst ↔ _
        rw [s,row]
      rw [List.mem_append,List.mem_append,cyRows,spreadRows,List.mem_filter,decide_eq_true_eq,hx]
      cases A.M.kind x <;> simp [admit]
    · refine List.nodup_append.mpr ⟨sn,cn,?_⟩
      intro x sx y cy eq
      subst y
      exact AuxKind.noConfusion (((row .single x).mp (s ▸ sx)).2.symm.trans ((cyRows x).mp cy).2.1)
    · intro x h y dh eq
      subst y
      have nd := ((spreadRows x).mp dh).2.1
      rcases List.mem_append.mp h with sx|cy
      · exact AuxKind.noConfusion (((row .single x).mp (s ▸ sx)).2.symm.trans nd)
      · exact AuxKind.noConfusion (((cyRows x).mp cy).2.1.symm.trans nd)
  simpa only [List.map_append,List.append_assoc,g] using (openPerm.append_left A.M.assisted).trans basePartition

def StampedRows (L : List (Fin (m+1+p)×PrimitiveBill (m+1+p))) : Prop :=
  ∀ e∈L,∀ hx : e.1∈A.U,Nonempty (Z.SelectedStamp A e.1 hx e.2)

theorem stamped_append {L R : List (Fin (m+1+p)×PrimitiveBill (m+1+p))}
    (l : Z.StampedRows A L) (r : Z.StampedRows A R) :
    Z.StampedRows A (L++R) :=
  fun e h hx=>(List.mem_append.mp h).elim (fun k=>l e k hx) (fun k=>r e k hx)

/-- A named early invoice on exactly the active original guest labels. -/
structure NamedSelectedPrefix where
  after : List (Edge N)
  trace : Z.EarlyRun Z.hostGraph Z.internalDebits after
  ledger : List (Fin N×PrimitiveBill N)
  names : (ledger.map Prod.fst).Perm A.U
  invoice : after.Perm (A.peelPaid++ledger.flatMap (fun a=>a.2.all))
  stamps : Z.StampedRows A ledger
  spreadCut : List (Edge N)
  spreadCore : List (Edge N)
  cutExact : ∀ e,onPanel Z.exceptionAndPassive e →
    (e∈spreadCut↔crossHits (Z.actualSpreadLabels A) Z.exceptionPassive e)
  coreTouchesW : ∀ e∈spreadCore,e.low∈Z.restLabels ∨ e.high∈Z.restLabels
  afterSplit : after.Perm (A.last++spreadCut++spreadCore)
  safe : SafeAux Z A ledger
  price : ∀ x,auxiliaryPrice ledger x≤10^33*A.U.length

namespace NamedSelectedPrefix

/-- All five columns refer to the same realized predecessor chronology
that supplied the named physical payments. -/
noncomputable def paid_quotes (B : Z.AuxPrefixBook A.M A.pre A.peelPaid)
    (Y : (p≤20*(spreadLabels Z A).length ∧ (spreadLabels Z A)≠[])→Z.SelectedPaidSpread A) :
    InstalledQuote.Book N :=
  (InstalledQuote.guarded Z A B).append
    (if h : p≤20*(spreadLabels Z A).length ∧ (spreadLabels Z A)≠[] then
      InstalledQuote.spread Z A (Y h) else InstalledQuote.Book.empty)

end NamedSelectedPrefix

include B in
theorem named_selected_prefix_measured
    (shape : p<8*A.U.length)
    (Y : (p≤20*(spreadLabels Z A).length ∧ (spreadLabels Z A)≠[])→Z.SelectedPaidSpread A)
    (cols : ∀ h (j : Fin (List.length (spreadLabels Z A))),
      (forestLoad (((Y h).actual.panel.ordered Z A (Y h).program).flatMap
        (SpreadRow.invoice Z A (Y h).program)) ((spreadLabels Z A).get j):Rat)≤
         100*(p:Rat)+(p:Rat)/1000) :
    ∃ P : Z.NamedSelectedPrefix A,(InstalledQuote.rows Z A P.ledger).Perm
      (NamedSelectedPrefix.paid_quotes Z A B Y) := by
  have guards : ∃ L : List (Fin N×PrimitiveBill N),(L.map Prod.fst)=A.M.assisted ∧
      A.pre.payment.Perm (A.peelPaid++L.flatMap (fun a=>a.2.all)) ∧ Z.StampedRows A L ∧ SafeAux Z A L ∧ (∀ x,auxiliaryPrice L x≤(10^10+2)*p) ∧
      (InstalledQuote.rows Z A L).Perm (InstalledQuote.guarded Z A B) := by
    rcases B.fromRun with none|⟨P,_,_,origin,ht,hd,hg,plan⟩
    · refine ⟨[],none.1.symm,by simpa using none.2.2.1,(fun _ h=>False.elim (List.not_mem_nil h)),
        SafeAux.nil Z A,(fun _=>Nat.zero_le _),?_⟩
      simpa only [InstalledQuote.Book.empty,InstalledQuote.guarded,none.2.1,none.2.2.2.1,none.2.2.2.2] using InstalledQuote.from_nil Z A
    · refine ⟨P.primitiveLedger Z A,P.primitive_names Z A,
        plan.trans ((P.primitive_invoice Z A P.initialArcs).symm.append_left _),?_,
        safe_guard Z A shape P,guard_price Z A P,?_⟩
      · intro e em hu
        obtain ⟨a,am,rfl⟩ := List.mem_map.mp em
        exact P.stamp_primitive Z A a am hu origin
      · simpa only [InstalledQuote.guarded,ht,hd,hg] using InstalledQuote.from_guard Z A P origin
  obtain ⟨G,gn,gi,gp,gs,gc,gq⟩ := guards
  let S := A.singles.originalBills Z A.M
  have sn := A.singles.originalBills_names Z A.M
  have ss := A.singles.originalBills_invoice Z A.M
  have cycles : ∃ C : List (Fin N×PrimitiveBill N),
      C.map Prod.fst=(if AuxiliaryJ≤cyclicSize A.M then A.M.labelList .cyclic else []) ∧
      A.last.Perm (A.middle++C.flatMap (fun a=>a.2.all)) ∧ Z.StampedRows A C ∧ SafeAux Z A C ∧
      (∀ x,auxiliaryPrice C x≤(A.U.length+Z.exceptionPassive.length)*AuxiliaryJ) ∧
      (InstalledQuote.rows Z A C).Perm InstalledQuote.Book.empty := by
    rcases A.cyclic with ⟨small,same⟩|⟨C,same⟩
    · exact ⟨[],by simp [Nat.not_le.mpr small],by simp [same],(fun _ h=>False.elim (List.not_mem_nil h)),
        SafeAux.nil Z A,(fun _=>Nat.zero_le _),InstalledQuote.from_nil Z A⟩
    · by_cases enough : AuxiliaryJ≤cyclicSize A.M
      · refine ⟨C.primitiveLedger Z A,by rw [ite_eq_left enough,C.primitive_names],
          by rw [C.primitive_invoice];exact same ▸ C.billing,?_,safe_cyclic Z A shape C,cyclic_price Z A C,InstalledQuote.from_cyclic Z A C⟩
        intro e em hu
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp em
        exact C.stamp_primitive Z A i hu
      · exact False.elim (enough C.enoughPaid)
  obtain ⟨C,cn,ci,cp,cs,cc,cq⟩ := cycles
  have oldQuotes : (InstalledQuote.rows Z A (G++S++C)).Perm (InstalledQuote.guarded Z A B) := by
    simpa only [InstalledQuote.rows_append,InstalledQuote.nil_right] using
      (gq.append (InstalledQuote.from_singles Z A A.singles)).append cq
  have sd : A.U.Nodup := (List.nodup_append.mp (List.nodup_append.mp Z.exception_separate).1).1.sublist
    A.peel.remain_sublist_native
  have sc (x) : auxiliaryPrice S x≤A.U.length+Z.exceptionPassive.length := by
    exact Nat.le_trans (single_price Z A A.singles x (sd.filter _)) (by split <;> omega)
  have ssafe := safe_single Z A shape A.singles
  have safePrefix := SafeAux.append Z A (SafeAux.append Z A gs ssafe) cs
  have priorRows := Z.stamped_append A (Z.stamped_append A gp (A.singles.stamp_primitive Z A)) cp
  have recorded := ci.trans (A.afterSingle.append_right _)
  have pre  := recorded.trans (((gi.append_right _).append_right _))
  have reordered : A.last.Perm (A.peelPaid++(G++S++C).flatMap (fun a=>a.2.all)) := by
    simpa only [List.flatMap_append,S,ss,List.append_assoc] using pre
  by_cases go : p≤20*(spreadLabels Z A).length ∧ (spreadLabels Z A)≠[]
  · let native := Y go
    let L := native.primitiveLedger Z A
    let old := A.peelPaid++(G++S++C).flatMap (fun a=>a.2.all)
    have transfer : (old++native.actual.panel.coreDelta Z A native.program++native.paid Z A).Perm
        (old++L.flatMap (fun a=>a.2.all)) := by
      rw [List.append_assoc]
      exact (native.primitive_invoice Z A).symm.append_left _
    have paid := (native.actual.pay.trans ((reordered.append_right _).append_right _)).trans transfer
    refine ⟨⟨native.actual.after,native.actual.run,G++S++C++L,?_,?_,?_,native.paid Z A,native.actual.panel.coreDelta Z A native.program,
      (fun e _ => native.actual.exactCut e),native.actual.panel.donorEdges Z A native.program,?_,?_,?_⟩,?_⟩
    · exact routeNames Z A gn sn cn (by rw [ite_eq_left go.1];exact native.primitive_names Z A)
    · simpa only [old,List.flatMap_append,List.append_assoc] using paid
    · apply Z.stamped_append A priorRows
      intro e em hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp em
      exact native.stamp_primitive Z A i hx
    · exact native.actual.pay.trans (by
        simp only [List.append_assoc]
        exact List.perm_append_comm.append_left _)
    · exact SafeAux.append Z A safePrefix (safe_spread Z A shape native)
    · intro x
      exact aux_total Z A shape G S C L x (gc x) (sc x) (cc x)
        (spread_price Z A native x (cols go))
    · simp only [InstalledQuote.rows_append,NamedSelectedPrefix.paid_quotes,dite_eq_left go]
      simpa only [InstalledQuote.rows_append] using oldQuotes.append (InstalledQuote.from_spread Z A native go.1)
  · have noSpread : Z.actualSpreadLabels A=[] := by
      by_cases room : p≤20*(spreadLabels Z A).length
      · have h : spreadLabels Z A=[] := Classical.not_not.mp (fun ne=>go ⟨room,ne⟩)
        simpa only [actualSpreadLabels,spreadLabels,List.filter_nil] using congrArg
          (fun L : List (Fin (m+1+p))=>L.filter (fun x=> !decide (x∈A.M.assisted))) h
      · exact Z.actual_spread_labels_empty A (Nat.lt_of_not_ge room)
    refine ⟨⟨A.last,A.chronology,G++S++C++[],?_,by simpa using reordered,
      by simpa only [List.append_nil] using priorRows,[],[],?_,(fun _ h=>False.elim (List.not_mem_nil h)),
      by simp,by simpa only [List.append_nil] using safePrefix,?_⟩,?_⟩
    · apply routeNames Z A gn sn cn
      by_cases room : p≤20*(spreadLabels Z A).length
      · rw [ite_eq_left room]
        exact (Classical.not_not.mp (fun he=>go ⟨room,he⟩)).symm
      · exact (ite_eq_right room).symm
    · intro e _
      rw [noSpread]
      simp [crossHits]
    · intro x
      exact aux_total Z A shape G S C [] x (gc x) (sc x) (cc x) (Nat.zero_le _)

    · simpa only [List.append_nil,NamedSelectedPrefix.paid_quotes,dite_eq_right go,InstalledQuote.nil_right] using oldQuotes

theorem named_selected_prefix (B : Z.AuxPrefixBook A.M A.pre A.peelPaid)
    (shape : p<8*A.U.length)
    (Y : (p≤20*(spreadLabels Z A).length ∧ (spreadLabels Z A)≠[])→Z.SelectedPaidSpread A)
    (cols : ∀ h (j : Fin (List.length (spreadLabels Z A))),
      (forestLoad (((Y h).actual.panel.ordered Z A (Y h).program).flatMap
        (SpreadRow.invoice Z A (Y h).program)) ((spreadLabels Z A).get j):Rat)≤
         100*(p:Rat)+(p:Rat)/1000) :
    Nonempty (Z.NamedSelectedPrefix A) := by
  obtain ⟨P,_⟩ := Z.named_selected_prefix_measured A B shape Y cols
  exact ⟨P⟩

end BHPT.SmallCore.Regular.Layout
