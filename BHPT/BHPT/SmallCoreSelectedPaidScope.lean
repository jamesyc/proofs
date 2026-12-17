module
public import BHPT.SmallCoreSelectedPaidFamily

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
    {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
    (A : Z.NativeAuxTape)
variable {x : Fin (m+1+p)} {hx : x∈A.U} {bill : PrimitiveBill (m+1+p)}
    (S : Z.SelectedStamp A x hx bill)

theorem SelectedStamp.aux_bill_scope (e : Edge (m+1+p)) (em : e∈S.input.earlier.bill) :
    onPanel (A.U++Z.exceptionPassive) e := by
  have pay := S.input.earlier.billExact.mem_iff.mpr em
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp pay
  have a := PartialEmbedding.mem_ownedSource.mp u.property
  have late : ¬(u.val.low∈S.input.old ∧ u.val.high∈S.input.old) := by
    simpa only [PartialEmbedding.resumeOwner,Bool.not_eq_true',decide_eq_false_iff_not] using a.2.2.2
  have adj : (Z.exceptionalFamily x).graph.Adj u.val.low u.val.high :=
    ⟨u.val,a.1,.inl ⟨rfl,rfl⟩⟩
  have both (c t : Fin (Z.exceptionalFamily x).order) (near : (Z.exceptionalFamily x).graph.Adj t c)
      (tip : t∈S.input.earlier.tips) :
      S.input.earlier.paidAt.image c∈A.U++Z.exceptionPassive ∧
      S.input.earlier.paidAt.image t∈A.U++Z.exceptionPassive := by
    obtain ⟨z,zm,leaf⟩ := S.input.spentAtAux t tip
    have same := withheld_only_parent _ _ _ _ leaf near
    have inOld : z∈S.input.old := S.input.date.oldNames.mem_iff.mp (List.mem_append_right _ zm)
    exact ⟨same ▸ (S.input.earlier.preserved z inOld).symm ▸ S.aux z zm,
      List.mem_append_right _ (S.passive t tip)⟩
  have addresses : S.input.earlier.paidAt.image u.val.low∈A.U++Z.exceptionPassive ∧
      S.input.earlier.paidAt.image u.val.high∈A.U++Z.exceptionPassive := by
    by_cases placed : u.val.low∈S.input.old
    · exact both _ _ ((Z.exceptionalFamily x).graph.adj_symm adj)
        ((List.mem_append.mp a.2.2.1).resolve_left (fun h=>late ⟨placed,h⟩))
    · exact (both _ _ adj ((List.mem_append.mp a.2.1).resolve_left placed)).symm
  rcases S.input.earlier.paidAt.transport_ends u with ⟨l,h⟩|⟨l,h⟩
  · exact ⟨l ▸ addresses.1,h ▸ addresses.2⟩
  · exact ⟨h ▸ addresses.2,l ▸ addresses.1⟩

theorem SelectedStamp.aux_bill_off_donors (e : Edge (m+1+p)) (em : e∈S.input.earlier.bill) :
    e.low∉Z.restLabels ∧ e.high∉Z.restLabels := by
  have h := S.aux_bill_scope Z A e em
  have separate (y : Fin (m+1+p)) (ym : y∈A.U++Z.exceptionPassive) : y∉Z.restLabels := by
    intro yw
    have q := (List.mem_append.mp ym).elim (fun h=>List.mem_append_left _ (A.peel.remain h))
      (List.mem_append_right Z.exceptionActive)
    exact (List.nodup_append.mp Z.exception_separate).2.2 y q y yw rfl
  exact ⟨separate _ h.1,separate _ h.2⟩

theorem NamedSelectedPrefix.aux_bill_off_donors (N : Z.NamedSelectedPrefix A) (i : Fin A.U.length)
    (e : Edge (m+1+p)) (em : e∈((N.family Z A).row i).earlier.bill) :
    e.low∉Z.restLabels ∧ e.high∉Z.restLabels :=
  (N.reading Z A i).aux_bill_off_donors Z A e em

end BHPT.SmallCore.Regular.Layout
