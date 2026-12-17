module
public import BHPT.SmallCoreExceptionalActualClasses
public import BHPT.SmallCoreExceptionalAuxiliaryCuts
public import BHPT.SmallCoreAssistedNativePeelInput

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

abbrev AuxiliaryJ := (10:Nat)^30

structure NativeAuxTape where
  U : List (Fin (m+1+p))
  peelPaid : List (Edge (m+1+p))
  peel : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive U peelPaid
  M : Z.ActualAux (U:=U)
  classes : ∀ x (hx : x∈U),∃ heavy : Bool,∀ u∈(M.original x hx).roster,
    largeSite U.length (tipCount (Z.exceptionalFamily x) u)=heavy
  pre : Z.AuxPrefix M
  assisted : M.assisted=[] ∨ ∃ A : Z.LargePanelReceipt M,A.last.prev=pre.payment ∧ A.H=pre.H
  singlesPaid : List (Edge (m+1+p))
  singles : Z.SingleHistory M (M.labelList .single) singlesPaid
  middle : List (Edge (m+1+p))
  afterSingle : middle.Perm (pre.payment++singlesPaid)
  last : List (Edge (m+1+p))
  chronology : Z.EarlyRun Z.hostGraph Z.internalDebits last
  cyclic : (cyclicSize M<AuxiliaryJ ∧ last=middle) ∨
    ∃ C : Z.CyclicMenuReceipt M middle (by decide +kernel : 0<AuxiliaryJ),C.next=last
  ordinaryFresh : pre.H.edges⊆(debitForest Z.hostGraph (Z.internalDebits++last)).edges
  selectedFresh : (cliqueZone U).edges⊆(debitForest Z.hostGraph (Z.internalDebits++last)).edges

abbrev NativeAuxTape.DonorStock (A : Z.NativeAuxTape) : Prop :=
  ∀ e (x : Fin (m+1+p)),x∈A.U →x∉Z.exceptionPassive++A.M.assisted++Z.restLabels →
    endpoint e x → (∃ y∈Z.restLabels,endpoint e y) →
    e∈(debitForest Z.hostGraph (Z.internalDebits++A.last)).edges

abbrev NativeAuxTape.DonorBound (A : Z.NativeAuxTape) : Prop :=
  ∀ x∈Z.restLabels,(targetsInto (Z.internalDebits++A.last) Z.restLabels x).length≤
    Z.restLabels.length/10+coreBudget n R

/-- Later single and cyclic debits only append to the actual prefix. -/
theorem NativeAuxTape.prefix_sub_last (A : Z.NativeAuxTape) :
    A.pre.payment⊆A.last := by
  intro e ep
  have m := A.afterSingle.mem_iff.mpr (List.mem_append_left _ ep)
  rcases A.cyclic with ⟨_,eq⟩|⟨C,eq⟩
  · exact eq.symm ▸ m
  · exact eq ▸ C.billing.mem_iff.mpr (List.mem_append_left _ m)

/-- Continue a specified largest-first peel, preserving its literal active
roster, payment list and peel history in the resulting auxiliary tape. -/
theorem native_aux_tape_ready_with_book {U : List (Fin (m+1+p))} {paid E : List (Edge (m+1+p))}
    (peel : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive U paid)
    (largest : peel.Largest) (prior : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (tape : E.Perm paid) (clear : ∀ e∈Z.internalDebits++E,¬onPanel (U++Z.exceptionPassive) e)
    (plan : Option (Z.LargeAssistLeafPlan U))
    (sc : Scale n R δ) (ok : Accepted G n R (kept F m D))
    (Rbig : 10^20≤R) (thin : 40*BlockClass.theta R≤β)
    (passiveSmall : (p:Rat)≤BlockClass.theta R*(n:Rat)) :
    ∃ A : Z.NativeAuxTape,
      A.U=U ∧ A.peelPaid=paid ∧ HEq A.peel peel ∧ A.peel.Largest ∧ A.DonorStock Z ∧ A.DonorBound Z ∧ A.peelPaid⊆A.pre.payment ∧
      ∃ book : Z.AuxPrefixBook A.M A.pre A.peelPaid,∀ L,plan=.some L →
        (∀ y,forestLoad book.tips y≤L.threshold+L.bump) ∧
        mass book.tips Prod.snd≤A.M.assisted.length*L.maxSize ∧
        (∀ y∈Z.restLabels,(targetsInto (Z.internalDebits++A.last) A.M.assisted y).length≤A.U.length/10000000000+1) ∧
        LargeStock.AssistedDebt book.donors A.U.length p A.M.assisted.length ∧
        DegreeForecast book.degrees Z.restLabels.length (coreBudget n R) A.M.assisted.length := by
  obtain ⟨M,types,stock⟩ := Z.native_auxiliary_classes peel sc ok thin passiveSmall
  obtain ⟨A,physical,side,rate,included,book,prices⟩ :=
    Z.native_auxiliary_prefix_with_book M peel prior tape clear plan sc ok thin passiveSmall
  have assisted : M.assisted=[] ∨ ∃ B : Z.LargePanelReceipt M,B.last.prev=A.payment ∧ B.H=A.H :=
    physical.elim (fun h => .inl h.1) .inr
  have sep : (U++Z.exceptionPassive).Nodup :=
    (List.nodup_append.mp Z.exception_separate).1.sublist (peel.remain_sublist_native.append_right _)
  have outer : (U++Z.exceptionPassive)⊆Z.outerLabels := fun x hm =>
    List.mem_append_left _ ((List.mem_append.mp hm).elim
      (fun u => List.mem_append_left _ (peel.remain u)) (List.mem_append_right _))
  have apart : ∀ x∈U,x∉Z.exceptionPassive := fun x h q =>
    (List.nodup_append.mp sep).2.2 x h x q rfl
  have avoid (e : Edge (m+1+p)) (h : onPanel U e) :
      e∉(cutZone Z.exceptionPassive M.assisted).edges := by
    intro mem
    obtain ⟨inPanel,off⟩ := mem_debitForest.mp mem
    have ends := clique_iff_onPanel.mp inPanel
    exact off (clique_iff_onPanel.mpr ⟨
      (List.mem_append.mp ends.1).resolve_left (apart _ h.1),
      (List.mem_append.mp ends.2).resolve_left (apart _ h.2)⟩)
  have earlier (e : Edge (m+1+p)) (em : e∈(cliqueZone U).edges) :
      e∈(debitForest Z.hostGraph (Z.internalDebits++A.payment)).edges := by
    have ends := clique_iff_onPanel.mp em
    exact A.survives e ⟨List.mem_append_left _ ends.1,List.mem_append_left _ ends.2⟩ (avoid e ends)
  have noPassive {L : List (Fin (m+1+p))} (e : Edge (m+1+p)) (em : e∈(cliqueZone U).edges) :
      ¬crossHits L Z.exceptionPassive e := by
    rintro ⟨_,⟨x,hx,ex⟩⟩
    have ends := clique_iff_onPanel.mp em
    exact ex.elim (fun eq => apart x (eq ▸ ends.1) hx) (fun eq => apart x (eq ▸ ends.2) hx)
  have singleApart : ∀ x∈M.labelList .single,x∉Z.exceptionPassive :=
    fun x hx => apart x ((M.in_group x .single).mp hx).1
  have afterS (new mid : List (Edge (m+1+p)))
      (S : Z.SingleHistory M (M.labelList .single) new)
      (P : mid.Perm (A.payment++new)) : (cliqueZone U).edges⊆
        (debitForest Z.hostGraph (Z.internalDebits++mid)).edges := by
    intro e em
    refine mem_debitForest.mpr ⟨Edge.mem_complete e,fun paid => ?_⟩
    have named := (P.append_left Z.internalDebits).mem_iff.mp paid
    rw [←List.append_assoc] at named
    exact (List.mem_append.mp named).elim ((mem_debitForest.mp (earlier e em)).2)
      (fun h => noPassive e em ((Z.single_payment_exact M S singleApart e).mp h))
  have payerNoW {L : List (Fin (m+1+p))} (Lsub : L⊆U)
      {e : Edge (m+1+p)} (toW : ∃ y∈Z.restLabels,endpoint e y) :
      ¬crossHits L Z.exceptionPassive e := by
    obtain ⟨y,yw,ey⟩ := toW
    intro crosses
    have atBoth := cross_on_panel (fun x h => apart x (Lsub h)) crosses
    have all : L++Z.exceptionPassive⊆Z.exceptionalLabels := fun _ h => (List.mem_append.mp h).elim
      (fun u => List.mem_append_left _ (peel.remain (Lsub u))) (List.mem_append_right _)
    have endpointY : y∈Z.exceptionalLabels := ey.elim (fun eq => eq ▸ all atBoth.1)
      (fun eq => eq ▸ all atBoth.2)
    exact (List.nodup_append.mp Z.exception_separate).2.2 _ endpointY _ yw rfl
  have startW (e : Edge (m+1+p)) (x : Fin (m+1+p)) (xu : x∈U)
      (outside : x∉Z.exceptionPassive++M.assisted++Z.restLabels) (hit : endpoint e x)
      (toW : ∃ y∈Z.restLabels,endpoint e y) :
      e∈(debitForest Z.hostGraph (Z.internalDebits++A.payment)).edges := by
    apply side e _ (fun h => outside (hit.elim (fun er => er ▸ h.1) (fun er => er ▸ h.2)))
    refine mem_debitForest.mpr ⟨Edge.mem_complete e,?_⟩
    intro em
    obtain ⟨y,yw,ye⟩ := toW
    rcases List.mem_append.mp em with internal|peeled
    · have names : Orientation.name (e.low,e.high)∈Z.internalDebits.map Subtype.val := by
        rw [Orientation.name,ite_eq_left (show (e.low,e.high).1.val≤(e.low,e.high).2.val from Nat.le_of_lt e.property)]
        exact List.mem_map.mpr ⟨e,internal,rfl⟩
      have xe : x∈Z.exceptionalLabels := List.mem_append_left _ (peel.remain xu)
      rcases hit with h|h
      · have key := Z.hit_internal_name names
        rw [←Orientation.name_swap (e.low,e.high),Prod.swap,←h] at key
        exact Z.exceptional_no_internal xe key
      · have key := Z.hit_internal_name names
        rw [←h] at key
        exact Z.exceptional_no_internal xe key
    · have pair := (peel.debit_spec (List.nodup_append.mp Z.exception_separate).1 e).mp
        (tape.mem_iff.mp peeled)
      exact (List.nodup_append.mp Z.exception_separate).2.2 y
        (ye.elim (fun eq => eq ▸ pair.1) (fun eq => eq ▸ pair.2.1)) y yw rfl
  have afterSW (new mid : List (Edge (m+1+p)))
      (S : Z.SingleHistory M (M.labelList .single) new) (P : mid.Perm (A.payment++new))
      (e : Edge (m+1+p)) (x : Fin (m+1+p)) (xu : x∈U) (outside : x∉Z.exceptionPassive++M.assisted++Z.restLabels)
      (hit : endpoint e x) (toW : ∃ y∈Z.restLabels,endpoint e y) :
      e∈(debitForest Z.hostGraph (Z.internalDebits++mid)).edges := by
    have q := P.append_left Z.internalDebits
    rw [←List.append_assoc] at q
    have foreign : e∉new := fun h => payerNoW (label_sub Z M .single) toW
      ((Z.single_payment_exact M S singleApart e).mp h)
    exact (rel_fresh q foreign).mpr (startW e x xu outside hit toW)
  have follows (old new : List (Edge (m+1+p))) (P : (Z.internalDebits++old).Perm new)
      (L : List (Edge (m+1+p))) (perm : old.Perm (A.payment++L))
      (off : ∀ e∈L,¬onPanel Z.restLabels e) :
      ∀ y∈Z.restLabels,(targetsInto new Z.restLabels y).length≤
          Z.restLabels.length/10+coreBudget n R := by
    intro y yw
    have q := (P.symm.trans (perm.append_left Z.internalDebits))
    rw [←List.append_assoc] at q
    have size := (targets_into_perm q Z.restLabels y).length_eq
    conv at size => rhs; rw [target_into_append,targets_into_empty L Z.restLabels y yw off,List.append_nil]
    rw [size]
    exact rate y yw
  have single_no_W (new : List (Edge (m+1+p)))
      (S : Z.SingleHistory M (M.labelList .single) new) :
      ∀ e∈new,¬onPanel Z.restLabels e := fun e hm scope =>
    payerNoW (label_sub Z M .single) ⟨e.low,scope.1,.inl rfl⟩
      ((Z.single_payment_exact M S singleApart e).mp hm)
  have outsidePass (next : List (Edge (m+1+p))) (more : List (Edge (m+1+p)))
      (named : next.Perm (A.payment++more)) (foreign : ∀ e∈more,¬crossHits Z.restLabels M.assisted e)
      (L) (h : plan=.some L) :
      (∀ y,forestLoad book.tips y≤L.threshold+L.bump) ∧
      mass book.tips Prod.snd≤M.assisted.length*L.maxSize ∧
      (∀ y∈Z.restLabels,(targetsInto (Z.internalDebits++next) M.assisted y).length≤U.length/10000000000+1) ∧
      LargeStock.AssistedDebt book.donors U.length p M.assisted.length ∧
      DegreeForecast book.degrees Z.restLabels.length (coreBudget n R) M.assisted.length := by
    obtain ⟨tip,weight,cap,debt,degree⟩ := prices L h
    refine ⟨tip,weight,?_,debt,degree⟩
    intro y yw
    have p := named.append_left Z.internalDebits
    rw [←List.append_assoc] at p
    have rate := (targets_into_perm p M.assisted y).length_eq
    conv at rate => rhs; rw [target_into_append,cross_targets_empty _ _ _ _ yw foreign,List.append_nil]
    rw [rate]
    exact cap y yw
  have singleOff (new : List (Edge (m+1+p))) (S : Z.SingleHistory M (M.labelList .single) new) :
      ∀ e∈new,¬crossHits Z.restLabels M.assisted e := by
    rintro e em ⟨_,_⟩
    exact payerNoW (label_sub Z M .single) ‹∃ y∈Z.restLabels,endpoint e y›
      ((Z.single_payment_exact M S singleApart e).mp em)
  obtain ⟨cyclicStock,singleStock⟩ := Z.native_auxiliary_budget peel.remain
    (List.nodup_append.mp sep).1 Rbig passiveSmall
  by_cases enough : AuxiliaryJ≤cyclicSize M
  · obtain ⟨new,mid,S,C,perm,rows⟩ := A.pay_cyclic_after_single Z M sep outer singleStock cyclicStock enough
    have afterC : (cliqueZone U).edges⊆(debitForest Z.hostGraph (Z.internalDebits++C.next)).edges := by
      intro e em
      refine mem_debitForest.mpr ⟨Edge.mem_complete e,fun paid => ?_⟩
      have named := (C.billing.append_left Z.internalDebits).mem_iff.mp paid
      rw [←List.append_assoc] at named
      exact (List.mem_append.mp named).elim ((mem_debitForest.mp (afterS new mid S perm em)).2)
        (fun h => noPassive e em ((C.exact_cut Z M e).mp h))
    refine ⟨⟨U,paid,peel,M,types,A,assisted,new,S,mid,perm,C.next,C.run,.inr ⟨C,rfl⟩,rows,afterC⟩,rfl,rfl,HEq.rfl,largest,?_,?_,included,book,?_⟩
    · intro e x xu outside hit toW
      have q := C.billing.append_left Z.internalDebits
      rw [←List.append_assoc] at q
      have foreign : e∉(List.finRange (cyclicSize M)).flatMap (fun i => (C.cut.guest i).paid) :=
        fun h => payerNoW (label_sub Z M .cyclic) toW ((C.exact_cut Z M e).mp h)
      exact (rel_fresh q foreign).mpr (afterSW new mid S perm e x xu outside hit toW)
    · have q := C.billing.trans (perm.append_right _)
      rw [List.append_assoc] at q
      exact follows C.next _ (.refl _) _ q (fun e hm scope =>
        (List.mem_append.mp hm).elim (fun a => single_no_W new S e a scope)
          (fun a => payerNoW (label_sub Z M .cyclic) ⟨e.low,scope.1,.inl rfl⟩ ((C.exact_cut Z M e).mp a)))
    · have q := C.billing.trans (perm.append_right _)
      rw [List.append_assoc] at q
      apply outsidePass _ _ q
      intro e em h
      exact (List.mem_append.mp em).elim (fun hs => singleOff _ S e hs h) (fun hc =>
        payerNoW (label_sub Z M .cyclic) h.1 ((C.exact_cut Z M e).mp hc))
  · obtain ⟨new,mid,⟨S⟩,⟨run⟩,perm,_,rows⟩ := A.pay_singles Z M sep outer singleStock
    exact ⟨⟨U,paid,peel,M,types,A,assisted,new,S,mid,perm,mid,run,
      .inl ⟨Nat.lt_of_not_ge enough,rfl⟩,rows,afterS new mid S perm⟩,rfl,rfl,HEq.rfl,largest,
        afterSW new mid S perm,follows mid _ (.refl _) new perm (single_no_W new S),included,book,outsidePass _ _ perm (singleOff _ S)⟩

theorem native_aux_tape_ready_on {U : List (Fin (m+1+p))} {paid E : List (Edge (m+1+p))}
    (peel : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive U paid)
    (largest : peel.Largest) (prior : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (tape : E.Perm paid) (clear : ∀ e∈Z.internalDebits++E,¬onPanel (U++Z.exceptionPassive) e)
    (sc : Scale n R δ) (ok : Accepted G n R (kept F m D))
    (Rbig : 10^20≤R) (thin : 40*BlockClass.theta R≤β)
    (passiveSmall : (p:Rat)≤BlockClass.theta R*(n:Rat)) :
    ∃ A : Z.NativeAuxTape,
      A.U=U ∧ A.peelPaid=paid ∧ HEq A.peel peel ∧ A.peel.Largest ∧ A.DonorStock Z ∧ A.DonorBound Z ∧ A.peelPaid⊆A.pre.payment := by
  obtain ⟨A,a,b,h,max,s,r,subset,_,_⟩ :=
    Z.native_aux_tape_ready_with_book peel largest prior tape clear none sc ok Rbig thin passiveSmall
  exact ⟨A,a,b,h,max,s,r,subset⟩

theorem native_aux_tape_ready_largest (sc : Scale n R δ) (ok : Accepted G n R (kept F m D))
    (Rbig : 10^20≤R) (thin : 40*BlockClass.theta R≤β)
    (passiveSmall : (p:Rat)≤BlockClass.theta R*(n:Rat)) :
    ∃ A : Z.NativeAuxTape,A.peel.Largest ∧ A.DonorStock Z ∧ A.DonorBound Z ∧ A.peelPaid⊆A.pre.payment := by
  obtain ⟨U,paid,E,peel,largest,⟨prior⟩,tape,clear⟩ := Z.native_peel_input_largest
  obtain ⟨A,_,_,_,max,stock,bound,included⟩ :=
    Z.native_aux_tape_ready_on peel largest prior tape clear sc ok Rbig thin passiveSmall
  exact ⟨A,max,stock,bound,included⟩

theorem native_aux_tape_ready (sc : Scale n R δ) (ok : Accepted G n R (kept F m D))
    (Rbig : 10^20≤R) (thin : 40*BlockClass.theta R≤β)
    (passiveSmall : (p:Rat)≤BlockClass.theta R*(n:Rat)) :
    ∃ A : Z.NativeAuxTape,A.DonorStock Z ∧ A.DonorBound Z := by
  obtain ⟨A,_,stock,bound,_⟩ := Z.native_aux_tape_ready_largest sc ok Rbig thin passiveSmall
  exact ⟨A,stock,bound⟩

theorem native_aux_tape_stock (sc : Scale n R δ) (ok : Accepted G n R (kept F m D))
    (Rbig : 10^20≤R) (thin : 40*BlockClass.theta R≤β)
    (passiveSmall : (p:Rat)≤BlockClass.theta R*(n:Rat)) :
    ∃ A : Z.NativeAuxTape,A.DonorStock Z := by
  obtain ⟨A,h,_⟩ := Z.native_aux_tape_ready sc ok Rbig thin passiveSmall
  exact ⟨A,h⟩

theorem native_aux_tape (sc : Scale n R δ) (ok : Accepted G n R (kept F m D))
    (Rbig : 10^20≤R) (thin : 40*BlockClass.theta R≤β)
    (passiveSmall : (p:Rat)≤BlockClass.theta R*(n:Rat)) :
    Nonempty Z.NativeAuxTape := by
  obtain ⟨A,_⟩ := Z.native_aux_tape_stock sc ok Rbig thin passiveSmall
  exact ⟨A⟩

end BHPT.SmallCore.Regular.Layout
