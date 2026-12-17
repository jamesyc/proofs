module
public import BHPT.SmallCoreExceptionalAuxiliaryPrefix

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {U : List (Fin (m+1+p))}

abbrev J := (10:Nat)^30
variable (M : AuxMenu Z.exceptionalFamily U n (coreBudget n R) (10^50)
  (U.length+Z.exceptionPassive.length) p J)

theorem label_sub (k : AuxKind) : M.labelList k⊆U := fun x hx => ((M.in_group x k).mp hx).1

theorem label_separate (a c : AuxKind) (diff : a≠c) :
    ∀ x∈M.labelList a,x∉M.labelList c := by
  intro x one other
  exact diff (((M.in_group x a).mp one).2.symm.trans ((M.in_group x c).mp other).2)

private theorem single_not_assisted : ∀ x∈M.labelList .single,x∉M.assisted := by
  intro x xs
  unfold AuxMenu.assisted
  split <;> split <;> simp only [List.mem_append,List.not_mem_nil,or_false,false_or]
  · exact fun e => e.elim (label_separate Z M .single .cyclic (by decide) x xs)
      (label_separate Z M .single .spread (by decide) x xs)
  · exact label_separate Z M .single .cyclic (by decide) x xs
  · exact label_separate Z M .single .spread (by decide) x xs
  · simp

private theorem cyclic_not_assisted (enough : J≤cyclicSize M) :
    ∀ x∈M.labelList .cyclic,x∉M.assisted := by
  intro x xs
  unfold AuxMenu.assisted
  rw [ite_eq_right (Nat.not_lt.mpr enough),List.nil_append]
  split
  · exact label_separate Z M .cyclic .spread (by decide) x xs
  · simp

private theorem endpoint_in_panel {w : Nat} {e : Edge w} {L : List (Fin w)}
    (on : onPanel L e) {x : Fin w} (hit : endpoint e x) : x∈L :=
  hit.elim (fun eq => eq ▸ on.1) (fun eq => eq ▸ on.2)

theorem cross_on_panel {w : Nat} {e : Edge w} {L P : List (Fin w)}
    (apart : ∀ x∈L,x∉P) (h : crossHits L P e) : onPanel (L++P) e := by
  obtain ⟨⟨x,xl,ex⟩,⟨y,yp,ey⟩⟩ := h
  have xy : x≠y := fun eq => apart x xl (eq.symm ▸ yp)
  have xp := List.mem_append_left P xl
  have ys := List.mem_append_right L yp
  unfold endpoint at ex ey
  unfold onPanel
  grind

theorem cross_misses_cut {w : Nat} {e : Edge w} {L P C : List (Fin w)}
    (apart : ∀ x∈L,x∉P) (off : ∀ x∈L,x∉C)
    (h : crossHits L P e) : e∉(cutZone P C).edges := by
  intro hm
  have atBoth := clique_iff_onPanel.mp (mem_debitForest.mp hm).1
  obtain ⟨x,hx,xm⟩ := h.1
  exact (List.mem_append.mp (endpoint_in_panel atBoth xm)).elim (apart x hx) (off x hx)

theorem rel_fresh {w : Nat} {H : Graph w} {A B debits : List (Edge w)}
    (after : B.Perm (A++debits)) {e : Edge w} (unused : e∉debits) :
    e∈(debitForest H B).edges ↔ e∈(debitForest H A).edges := by
  simp only [mem_debitForest]
  exact ⟨fun ⟨h,ne⟩ => ⟨h,fun em => ne (after.mem_iff.mpr (List.mem_append_left _ em))⟩,
    fun ⟨h,ne⟩ => ⟨h,fun em => (List.mem_append.mp (after.mem_iff.mp em)).elim ne unused⟩⟩

theorem active_geometry {D₀ : List (Edge (m+1+p))}
    (peel : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive U D₀) :
    (U++Z.exceptionPassive).Nodup ∧ (U++Z.exceptionPassive)⊆Z.outerLabels ∧
      ∀ x∈U,x∉Z.exceptionPassive := by
  have nd : (U++Z.exceptionPassive).Nodup :=
    (List.nodup_append.mp Z.exception_separate).1.sublist (peel.remain_sublist_native.append_right _)
  have l : (U++Z.exceptionPassive)⊆Z.exceptionalLabels :=
    fun x h => (List.mem_append.mp h).elim
      (fun a => List.mem_append_left _ (peel.remain a)) (List.mem_append_right _)
  exact ⟨nd,fun x h => List.mem_append_left _ (l h),
    fun x hx hy => (List.nodup_append.mp nd).2.2 x hx x hy rfl⟩

/-- The actual full single cut, retaining the source roots and
selected K_Z sites, with the exact (not merely a subset) ledger update. -/
theorem AuxPrefix.pay_singles (A : Z.AuxPrefix M)
    (geo : (U++Z.exceptionPassive).Nodup)
    (outer : (U++Z.exceptionPassive)⊆Z.outerLabels)
    (stock : 10*(U.length+Z.exceptionPassive.length+10000*U.length)≤n) :
    ∃ new next : List (Edge (m+1+p)),
    Nonempty (Z.SingleHistory M (M.labelList .single) new) ∧
    Nonempty (Z.EarlyRun Z.hostGraph Z.internalDebits next) ∧
    next.Perm (A.payment++new) ∧
    (∀ e,e∈new↔crossHits (M.labelList .single) Z.exceptionPassive e) ∧
    (∀ e∈A.H.edges,e∈(debitForest Z.hostGraph (Z.internalDebits++next)).edges) := by
  let L := M.labelList .single
  let Q := Z.exceptionPassive
  have weak : (L++Q)⊆U++Q := fun x hx => (List.mem_append.mp hx).elim
    (fun h => List.mem_append_left _ (label_sub Z M .single h)) (List.mem_append_right _)
  have nd : (L++Q).Nodup := geo.sublist ((List.filter_sublist).append_right _)
  have sep : ∀ x∈L,x∉Q := fun x a b => (List.nodup_append.mp nd).2.2 x a x b rfl
  have fresh (x : Fin (m+1+p)) (hx : x∈L) (e : Edge (m+1+p))
      (em : e∈Z.internalDebits++A.payment) (ex : endpoint e x) :
      ¬∃ y∈Q,endpoint e y := by
    intro h
    have cut : crossHits L Q e := ⟨⟨x,hx,ex⟩,h⟩
    have all := cross_on_panel sep cut
    have free := A.survives e ⟨weak all.1,weak all.2⟩
      (cross_misses_cut sep (single_not_assisted Z M) cut)
    exact (mem_debitForest.mp free).2 em
  obtain ⟨new,next,⟨hist⟩,run,perm⟩ := A.run.pay_all_single_auxiliary Z M L (fun _ h => h)
    nd (fun _ h => outer (weak h)) fresh stock
  have exactNew := Z.single_payment_exact M hist sep
  refine ⟨new,next,⟨hist⟩,run,perm,exactNew,?_⟩
  intro e em
  have row := (A.exactRows e).mp em
  have no : e∉new := fun h => cross_misses_cut sep (single_not_assisted Z M) ((exactNew e).mp h) row.1
  have before := perm.append_left Z.internalDebits
  rw [←List.append_assoc] at before
  exact (rel_fresh before no).mpr row.2

/-- Cyclic debts are the exact physical cut, not assigned credits. -/
theorem CyclicMenuReceipt.exact_cut {E : List (Edge (m+1+p))} {jp : 0<J}
    (C : Z.CyclicMenuReceipt M E jp) (e : Edge (m+1+p)) :
    e∈(List.finRange (cyclicSize M)).flatMap (fun i => (C.cut.guest i).paid) ↔
      crossHits (M.labelList .cyclic) Z.exceptionPassive e := by
  rw [C.cut.paidAll]
  constructor
  · rintro ⟨x,y,hx,hy⟩
    exact ⟨⟨cyclicAddress M x,List.get_mem _ _,hx⟩,
      ⟨cyclicHead y,Z.cyclicHead_mem y,hy⟩⟩
  · rintro ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩
    obtain ⟨i,eI⟩ := List.get_of_mem hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    refine ⟨i,j,?_,ey⟩
    change (M.labelList .cyclic).get i=x at eI
    change endpoint e ((M.labelList .cyclic).get i)
    rwa [eI]

/-- After the true single tape, every input edge for the cyclic tape
still exists, and the actual ordinary rows still agree with their graph.
This composes the native maps in chronological order without assuming
either group's edges fresh as a new hypothesis. -/
theorem AuxPrefix.pay_cyclic_after_single (A : Z.AuxPrefix M)
    (geo : (U++Z.exceptionPassive).Nodup)
    (outer : (U++Z.exceptionPassive)⊆Z.outerLabels)
    (singleStock : 10*(U.length+Z.exceptionPassive.length+10000*U.length)≤n)
    (cyclicStock : 10*(J*p+10000*U.length)≤n) (enough : J≤cyclicSize M) :
    ∃ new mid : List (Edge (m+1+p)),
    ∃ _S : Z.SingleHistory M (M.labelList .single) new,
    ∃ C : Z.CyclicMenuReceipt M mid (by decide +kernel : 0<J),
      mid.Perm (A.payment++new) ∧
      (∀ e∈A.H.edges,e∈(debitForest Z.hostGraph (Z.internalDebits++C.next)).edges) := by
  let L := M.labelList .cyclic
  let P := Z.exceptionPassive
  have nd := (List.nodup_append.mp geo).1
  have allApart : ∀ x∈U,x∉P := fun x a b => (List.nodup_append.mp geo).2.2 x a x b rfl
  have sep : ∀ x∈L,x∉P := fun x a => allApart x (label_sub Z M .cyclic a)
  have singlesApart : ∀ x∈M.labelList .single,x∉P :=
    fun x a => allApart x (label_sub Z M .single a)
  obtain ⟨new,mid,⟨S⟩,⟨run⟩,tape,exactNew,rows⟩ := A.pay_singles Z M geo outer singleStock
  have request (x : Fin (m+1+p)) (hx : x∈L) (y : Fin (m+1+p)) (hy : y∈P) :
      Orientation.name (x,y)∉(Z.internalDebits++mid).map Subtype.val := by
    intro h
    obtain ⟨e,em,eq⟩ := List.mem_map.mp h
    have hxne : x≠y := fun a => sep x hx (a.symm ▸ hy)
    have ends := name_endpoints hxne eq
    have cuts : crossHits L P e := ⟨⟨x,hx,ends.1⟩,⟨y,hy,ends.2⟩⟩
    have untouched : e∉new := fun g => avoid_other_group sep singlesApart
      (label_separate Z M .cyclic .single (by decide)) cuts ((exactNew e).mp g)
    have before := tape.append_left Z.internalDebits
    rw [←List.append_assoc] at before
    have cutArea := cross_on_panel sep cuts
    have area : (L++P)⊆U++P := fun _ h => (List.mem_append.mp h).elim
      (fun b => List.mem_append_left _ (label_sub Z M .cyclic b)) (List.mem_append_right _)
    have free := A.survives e ⟨area cutArea.1,area cutArea.2⟩
      (cross_misses_cut sep (cyclic_not_assisted Z M enough) cuts)
    exact (mem_debitForest.mp ((rel_fresh before untouched).mpr free)).2 em
  obtain ⟨C⟩ := Z.native_cyclic_menu M run (by decide +kernel) enough nd cyclicStock
    (fun u hu => outer (List.mem_append_left _ hu)) allApart request
  refine ⟨new,mid,S,C,tape,?_⟩
  intro e em
  have row := (A.exactRows e).mp em
  have unused : e∉(List.finRange (cyclicSize M)).flatMap (fun i => (C.cut.guest i).paid) :=
    fun h => cross_misses_cut sep (cyclic_not_assisted Z M enough) ((C.exact_cut Z M e).mp h) row.1
  have before := C.billing.append_left Z.internalDebits
  rw [←List.append_assoc] at before
  exact (rel_fresh before unused).mpr (rows e em)

end BHPT.SmallCore.Regular.Layout
