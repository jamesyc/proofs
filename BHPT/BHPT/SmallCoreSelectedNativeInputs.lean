module
public import BHPT.SmallCoreSelectedHeavyRoutes
public import BHPT.SmallCoreExceptionalCutOwner

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted ExceptionalCyclic DiffuseOwner

variable {T : Tree} {w : Nat} {old : List (Fin T.order)} {H : Graph w}
  {core : PartialEmbedding T.graph H old}

/-- Exact old auxiliary cut of a real original guest. The completed
prefix and the same leaf names are retained alongside its invoice.
A subsequent phase can use the core-only projected seed, but it must
reattach these same names and physical positions, not a new sample. -/
structure AuxSnapshot (core : PartialEmbedding T.graph H old) where
  tips : List (Fin T.order)
  paidAt : PartialEmbedding T.graph H (old++tips)
  preserved : ∀ u∈old,paidAt.image u=core.image u
  tipND : tips.Nodup
  leaves : ∀ t∈tips,∃ u∈old,t∈withheldLeaves T.graph u
  new : ∀ t∈tips,t∉old
  bill : List (Edge w)
  billExact : (paidAt.payment (PartialEmbedding.resumeOwner old)).Perm bill

namespace AuxSnapshot
def of_cyclic {A : Graph w} {p J : Nat} {head : Fin p→Fin w} {site : Fin J→Fin T.order} {jp : 0<J}
    (R : OriginalCyclicReceipt (A:=A) core head site jp) (live : ∀ j,site j∈old) :
    AuxSnapshot core where
  tips := (List.finRange p).map R.leaf
  paidAt := R.out
  preserved := R.extendsOld
  tipND := List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun h e=>h (R.leafInj e)))
  leaves := by
    intro u um
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp um
    exact ⟨site (phase jp j),live _,R.parent j⟩
  new := by
    intro u um
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp um
    exact R.new _
  bill := R.paid
  billExact := R.suffix_payment_exact live

theorem of_cyclic_tip_host {A : Graph w} {p J : Nat} {head : Fin p→Fin w} {site : Fin J→Fin T.order} {jp : 0<J}
    (R : OriginalCyclicReceipt (A:=A) core head site jp) (live : ∀ j,site j∈old)
    {P : List (Fin w)} (inside : ∀ j,head j∈P) :
    ∀ u∈(of_cyclic R live).tips,(of_cyclic R live).paidAt.image u∈P := by
  intro u um
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp um
  exact (R.assigned j).symm ▸ inside j

end AuxSnapshot

/-- One member of a common exact dated selection family. Quantitative
routing is tied to the same immutable source class and same snapshots. -/
structure NativeSelectedInput {n b K q m : Nat} (U : EligibleSource T n b K q)
    (H : Graph w) where
  old : List (Fin T.order)
  core : PartialEmbedding T.graph H old
  date : HeavyOriginalDate T H old core
  earlier : AuxSnapshot core
  spentAtAux : ∀ t∈earlier.tips,∃ u∈date.aux,t∈withheldLeaves T.graph u
  source : (date.selected++date.aux)⊆U.roster
  lower : 10000*m≤mass date.selected (tipCount T)
  upper : mass date.selected (tipCount T)≤10000*m+q

namespace NativeSelectedInput
variable {n b K q m : Nat} {U : EligibleSource T n b K q}
    (A : NativeSelectedInput (m:=m) U H)

theorem original_uniform_class (heavy : Bool)
    (classify : ∀ u∈U.roster,largeSite m (tipCount T u)=heavy) :
    ∀ u∈A.date.selected++A.date.aux,largeSite m (tipCount T u)=heavy :=
  fun _ h=>classify _ (A.source h)

theorem chosen_weight_bracket (small : q≤9*m) :
    10000*m≤mass A.date.selected (tipCount T) ∧ mass A.date.selected (tipCount T)≤10009*m :=
  ⟨A.lower,by have h := A.upper; omega⟩

theorem native_unit_stock :
    ∀ u∈A.date.selected++A.date.aux,K≤tipCount T u :=
  fun _ h=>(U.bounds _ (A.source h)).1

theorem exact_old_domain :
    ∀ t∈A.old++A.earlier.tips,t∈T.coreLabels ∨ ∃ u∈A.date.aux,t∈withheldLeaves T.graph u := by
  intro t h
  exact (List.mem_append.mp h).elim
    (fun h=>.inl (A.date.allCore.mem_iff.mp
      (List.mem_append_left _ (A.date.oldNames.mem_iff.mpr h))))
    (fun h=>.inr (A.spentAtAux _ h))

theorem keep_selected_fans (live : List (Fin T.order))
    (newCore : ∀ t∈live,t∈A.old++A.earlier.tips ∨ t∈T.coreLabels) :
    ∀ u∈A.date.selected,∀ t∈withheldLeaves T.graph u,t∉live :=
  all_selected_tips_unspent T A.date.selected A.date.aux live
    (fun u um ua=>(List.nodup_append.mp A.date.picked).2.2 u um u ua rfl)
    (fun t bt=>(newCore t bt).elim (A.exact_old_domain t) Or.inl)

end NativeSelectedInput
end BHPT.SmallCore.ExceptionalSelected
