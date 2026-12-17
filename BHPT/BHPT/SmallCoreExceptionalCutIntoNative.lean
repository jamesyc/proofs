module
public import BHPT.SmallCoreExceptionalCutOwner

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open ExceptionalCyclic Assisted
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {T : Tree} {H A : Graph (m+1+p)} {old : List (Fin T.order)}
    {f : PartialEmbedding T.graph H old} {head : Fin p→Fin (m+1+p)}
    {site : Fin J→Fin T.order} {jp : 0<J}

/-- Append one actual cyclic or spread cut payment to the native
layout. Its already-placed whole core is merely read; only the actual
new originally named tips are included in the next host debit. -/
theorem EarlyRun.pay_native_cut_row {E : List (Edge (m+1+p))}
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (R : OriginalCyclicReceipt (A:=A) f head site jp) (siteLive : ∀ j,site j∈old)
    (fresh : ∀ e∈R.paid,e∉Z.internalDebits++E)
    (oldOuter : ∀ u∈old,f.image u∈Z.outerLabels)
    (headOuter : ∀ j,head j∈Z.outerLabels) :
    ∃ next : List (Edge (m+1+p)),Nonempty (Z.EarlyRun Z.hostGraph Z.internalDebits next) ∧
      next.Perm (E++R.paid) := by
  let P := f.overComplete
  let L := old++(List.finRange p).map R.leaf
  let O := R.out.overComplete
  have sub : old⊆L := fun _ h => List.mem_append_left _ h
  have eq := R.suffix_payment_exact siteLive
  have fits : O.payment (fun _ => true)⊆(P.ownResidual (Z.internalDebits++E)).edges := by
    intro e h
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
    have info := PartialEmbedding.mem_ownedSource.mp s.property
    refine mem_debitForest.mpr ⟨Edge.mem_complete _,?_⟩
    intro fail
    have mm := List.mem_filter.mp fail
    have noOld : O.transport s∉P.payment (fun _ => true) := by simpa using mm.2
    by_cases both : s.val.low∈old ∧ s.val.high∈old
    · let a : PartialEmbedding.OwnedSource T.graph old (fun _ => true) :=
        ⟨s.val,PartialEmbedding.mem_ownedSource.mpr ⟨info.1,both.1,both.2,rfl⟩⟩
      have bill : P.transport a∈P.payment (fun _ => true) :=
        List.mem_map.mpr ⟨a,List.mem_attach _ _,rfl⟩
      have eq : O.transport s=P.transport a := by
        unfold PartialEmbedding.transport
        change Edge.ofDistinct (R.out.image s.val.low) (R.out.image s.val.high) _=
          Edge.ofDistinct (f.image s.val.low) (f.image s.val.high) _
        congr 1
        · exact R.extendsOld _ both.1
        · exact R.extendsOld _ both.2
      exact noOld (eq.symm ▸ bill)
    · let a : PartialEmbedding.OwnedSource T.graph L (PartialEmbedding.resumeOwner old) :=
        ⟨s.val,PartialEmbedding.mem_ownedSource.mpr ⟨info.1,info.2.1,info.2.2.1,
          by simp [PartialEmbedding.resumeOwner,both]⟩⟩
      have mem : O.transport s∈R.out.payment (PartialEmbedding.resumeOwner old) :=
        List.mem_map.mpr ⟨a,List.mem_attach _ _,rfl⟩
      exact fresh _ (eq.mem_iff.mp mem) mm.1
  let nxt := O.rehostPaid fits
  have keeps : ∀ u∈old,nxt.image u=P.image u := R.extendsOld
  have placed : ∀ u∈L,nxt.image u∈Z.outerLabels := by
    intro u h
    rcases List.mem_append.mp h with old|new
    · exact (keeps u old).symm ▸ oldOuter u old
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp new
      exact (R.assigned j).symm ▸ headOuter j
  obtain ⟨next,receipt,bill⟩ := run.append_native_resume Z P nxt keeps sub placed
  exact ⟨next,receipt,bill.trans (eq.append_left E)⟩

end BHPT.SmallCore.Regular.Layout
