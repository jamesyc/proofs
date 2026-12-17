module
public import BHPT.SmallCoreExceptionalActualTape
public import BHPT.SmallCoreExceptionalSpreadProgram
public import BHPT.SmallCoreSpecialSplice

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
  (A : Z.NativeAuxTape)

private theorem after_singles : A.pre.payment⊆A.middle :=
  fun _ h => A.afterSingle.mem_iff.mpr (List.mem_append_left _ h)

private theorem before_cyclic : A.middle⊆A.last := by
  rcases A.cyclic with ⟨_, same⟩ | ⟨C, same⟩
  · rw [same]; exact fun _ h => h
  · intro e em
    rw [←same]
    exact C.billing.mem_iff.mpr (List.mem_append_left _ em)

private theorem survives_cyclic (e : Edge (m+1+p))
    (large : AuxiliaryJ≤cyclicSize A.M)
    (h : crossHits (A.M.labelList .cyclic) Z.exceptionPassive e) : e∈A.last := by
  rcases A.cyclic with ⟨small,_⟩ | ⟨C,same⟩
  · exact (Nat.not_lt.mpr large small).elim
  · rw [←same]
    exact C.billing.mem_iff.mpr (List.mem_append_right _ ((C.exact_cut Z A.M e).mpr h))

private theorem survivor_apart {x : Fin (m+1+p)} (hx : x∈A.U) (hp : x∈Z.exceptionPassive) :
    False := (List.nodup_append.mp (List.nodup_append.mp Z.exception_separate).1).2.2
      x (A.peel.remain hx) x hp rfl

noncomputable def actualSpreadLabels :=
  (A.M.labelList .spread).filter (fun x => !decide (x∈A.M.assisted))

theorem actual_spread_labels (x : Fin (m+1+p)) :
    x∈Z.actualSpreadLabels A ↔ x∈A.M.labelList .spread ∧ x∉A.M.assisted := by
  simp [actualSpreadLabels]

private theorem native_cross_partition {x y : Fin (m+1+p)} {e : Edge (m+1+p)}
    (xu : x∈A.U) (yp : y∈Z.exceptionPassive) (ex : endpoint e x) (ey : endpoint e y) :
    e∈A.last ∨ crossHits (Z.actualSpreadLabels A) Z.exceptionPassive e ∨
      e∈(cutZone Z.exceptionPassive A.M.assisted).edges := by
  by_cases a : x∈A.M.assisted
  · refine .inr (.inr ?_)
    have xy : x≠y := fun h => survivor_apart Z A xu (h.symm ▸ yp)
    have both : onPanel (Z.exceptionPassive++A.M.assisted) e := by
      have xp := List.mem_append_right Z.exceptionPassive a
      have yv := List.mem_append_left A.M.assisted yp
      unfold endpoint at ex ey
      unfold onPanel
      grind
    refine mem_debitForest.mpr ⟨clique_iff_onPanel.mpr both,fun hm => ?_⟩
    have ends := clique_iff_onPanel.mp hm
    exact survivor_apart Z A (A.M.assisted_inside
      (ey.elim (fun q => q ▸ ends.1) (fun q => q ▸ ends.2))) yp
  · cases kind : A.M.kind x with
    | single =>
      have single : x∈A.M.labelList .single := (A.M.in_group x .single).mpr ⟨xu,kind⟩
      have apart (z) (h : z∈A.M.labelList .single) (u : z∈Z.exceptionPassive) : False :=
        survivor_apart Z A ((A.M.in_group z .single).mp h).1 u
      have paid := (Z.single_payment_exact A.M A.singles apart e).mpr ⟨⟨x,single,ex⟩,⟨y,yp,ey⟩⟩
      exact .inl (before_cyclic Z A (A.afterSingle.mem_iff.mpr (List.mem_append_right _ paid)))
    | cyclic =>
      have cyc : x∈A.M.labelList .cyclic := (A.M.in_group x .cyclic).mpr ⟨xu,kind⟩
      have large : AuxiliaryJ≤cyclicSize A.M := by
        apply Nat.le_of_not_gt
        intro small
        apply a
        unfold AuxMenu.assisted
        apply List.mem_append_left
        rw [ite_eq_left small]
        exact cyc
      exact .inl (survives_cyclic Z A e large ⟨⟨x,cyc,ex⟩,⟨y,yp,ey⟩⟩)
    | spread =>
      have src : x∈A.M.labelList .spread := (A.M.in_group x .spread).mpr ⟨xu,kind⟩
      exact .inr (.inl ⟨⟨x,(Z.actual_spread_labels A x).mpr ⟨src,a⟩,ex⟩,⟨y,yp,ey⟩⟩)

private theorem no_double' {e : Edge (m+1+p)} (h : onPanel A.U e) :
    e∉(cutZone Z.exceptionPassive A.M.assisted).edges := by
  intro hq
  have ends := clique_iff_onPanel.mp (mem_debitForest.mp hq).1
  have a := (List.mem_append.mp ends.1).resolve_left (survivor_apart Z A h.1)
  have b := (List.mem_append.mp ends.2).resolve_left (survivor_apart Z A h.2)
  exact (mem_debitForest.mp hq).2 (clique_iff_onPanel.mpr ⟨a,b⟩)

/-- The exact passive graph after all genuine large-branch debts have been
paid. The cut receipts specify the spent edges, not a second host graph.
The chronology itself certifies uniqueness across all four tapes. -/
theorem native_large_residual {E spreadPaid selectedPaid donorPaid : List (Edge (m+1+p))}
    (peel : A.peelPaid⊆A.pre.payment)
    (spread_exact : ∀ e, onPanel Z.exceptionAndPassive e →
      (e∈spreadPaid ↔ crossHits (Z.actualSpreadLabels A) Z.exceptionPassive e))
    (selected_exact : ∀ e,e∈selectedPaid↔onPanel A.U e)
    (donor : ∀ e∈donorPaid,(e.low∈Z.restLabels ∨ e.high∈Z.restLabels) ∨
      (e.low∉Z.exceptionPassive ∧ e.high∉Z.exceptionPassive))
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (bill : E.Perm (A.last++spreadPaid++selectedPaid++donorPaid)) :
    (∀ e,e∈(debitForest (cliqueZone Z.exceptionAndPassive) E).edges ↔ e∈A.pre.H.edges) ∧
    Nonempty (PassiveRows A.pre.H p) ∧
    (Z.internalDebits++E).Nodup := by
  refine ⟨?_,⟨A.pre.rows⟩,run.disjoint Z Z.internal_debits_nodup⟩
  intro e
  simp only [mem_debitForest,clique_iff_onPanel,bill.mem_iff,List.mem_append]
  constructor
  · rintro ⟨geo,fresh⟩
    have oldFresh : e∉A.last := fun em => fresh (.inl (.inl (.inl em)))
    have spreadFresh : e∉spreadPaid := fun em => fresh (.inl (.inl (.inr em)))
    have selectedFresh : ¬onPanel A.U e := fun on =>
      fresh (.inl (.inr ((selected_exact e).mpr on)))
    have nd : (Z.exceptionActive++Z.exceptionPassive).Nodup :=
      (List.nodup_append.mp Z.exception_separate).1
    have original : onPanel (Z.exceptionActive++Z.exceptionPassive) e := geo
    have rem : onPanel (A.U++Z.exceptionPassive) e := by
      apply Classical.byContradiction
      intro no
      have bill := (A.peel.debit_spec nd e).mpr ⟨original.1,original.2,no⟩
      exact oldFresh (before_cyclic Z A (after_singles Z A (peel bill)))
    have cuts : e∈(cutZone Z.exceptionPassive A.M.assisted).edges := by
      have cross {x y} (xu : x∈A.U) (yp : y∈Z.exceptionPassive)
          (ex : endpoint e x) (ey : endpoint e y) : e∈(cutZone Z.exceptionPassive A.M.assisted).edges :=
        (native_cross_partition Z A xu yp ex ey).elim
          (fun h => (oldFresh h).elim)
          (fun h => h.elim (fun paid => (spreadFresh ((spread_exact e geo).mpr paid)).elim) id)
      rcases List.mem_append.mp rem.1 with al|al <;> rcases List.mem_append.mp rem.2 with ah|ah
      · exact (selectedFresh ⟨al,ah⟩).elim
      · exact cross al ah (.inl rfl) (.inr rfl)
      · exact cross ah al (.inr rfl) (.inl rfl)
      · refine mem_debitForest.mpr ⟨clique_iff_onPanel.mpr
          ⟨List.mem_append_left _ al,List.mem_append_left _ ah⟩,?_⟩
        exact fun contra => survivor_apart Z A (A.M.assisted_inside (clique_iff_onPanel.mp contra).1) al
    apply (A.pre.exactRows e).mpr
    refine ⟨cuts,mem_debitForest.mpr ⟨Edge.mem_complete e,?_⟩⟩
    intro paid
    rcases List.mem_append.mp paid with base|before
    · exact Z.exceptional_no_internal (x:=e.low) geo.2 (by
        have name : Orientation.name (e.low,e.high)=e.val := by
          rw [Orientation.name,ite_eq_left (show e.low.val≤e.high.val from Nat.le_of_lt e.property)]
          rfl
        exact Z.hit_internal_name (name.symm ▸ List.mem_map_of_mem base))
    · exact oldFresh (before_cyclic Z A (after_singles Z A before))
  · intro eh
    have geo : onPanel Z.exceptionAndPassive e := A.pre.rowEnds e eh
    have row := (A.pre.exactRows e).mp eh
    refine ⟨geo,?_⟩
    rintro (((past | sp) | kz) | dn)
    · exact (mem_debitForest.mp (A.ordinaryFresh eh)).2 (List.mem_append_right _ past)
    · obtain ⟨⟨x,hx,atx⟩,_⟩ := (spread_exact e geo).mp sp
      obtain ⟨group,off⟩ := (Z.actual_spread_labels A x).mp hx
      have ends := clique_iff_onPanel.mp (mem_debitForest.mp row.1).1
      have xrow : x∈Z.exceptionPassive++A.M.assisted :=
        atx.elim (fun q => q ▸ ends.1) (fun q => q ▸ ends.2)
      exact (List.mem_append.mp xrow).elim
        (survivor_apart Z A ((A.M.in_group x .spread).mp group).1) off
    · exact no_double' Z A ((selected_exact e).mp kz) row.1
    · rcases donor e dn with w|⟨nl,nh⟩
      · exact w.elim
          (fun hm => (List.nodup_append.mp Z.exception_separate).2.2 _ geo.1 _ hm rfl)
          (fun hm => (List.nodup_append.mp Z.exception_separate).2.2 _ geo.2 _ hm rfl)
      · have ends := clique_iff_onPanel.mp (mem_debitForest.mp row.1).1
        exact (mem_debitForest.mp row.1).2 (clique_iff_onPanel.mpr
          ⟨(List.mem_append.mp ends.1).resolve_left nl,(List.mem_append.mp ends.2).resolve_left nh⟩)

end BHPT.SmallCore.Regular.Layout
