module
public import BHPT.SmallCoreExceptionalCutIntoNative
public import BHPT.SmallCoreExceptionalSpreadPay

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open ExceptionalCyclic Assisted ExceptionalSpread
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {A : Family c} {H G' : Graph (m+1+p)}
    {old : (i : Fin c)→List (Fin (A i).order)}
    {f : (i : Fin c)→PartialEmbedding (A i).graph H (old i)}
    {head : Fin p→Fin (m+1+p)}
    {sites : (i : Fin c)→Fin J→Fin (A i).order} {jp : 0<J}

/-- Common physical cut replay. The cyclic or spread factorization
provides distinct concrete tips; this operation links each tip to its
original guest on the *same* accumulating Layout history. -/
theorem EarlyRun.pay_cut_table {E : List (Edge (m+1+p))}
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (table : (i : Fin c)→OriginalCyclicReceipt (A:=G') (f i) head (sites i) jp)
    (order : List (Fin c))
    (distinct : (order.flatMap (fun i => (table i).paid)).Nodup)
    (fresh : ∀ e∈order.flatMap (fun i => (table i).paid),e∉Z.internalDebits++E)
    (siteLive : ∀ i j,sites i j∈old i)
    (outer : ∀ i u,u∈old i→(f i).image u∈Z.outerLabels)
    (heads : ∀ h,head h∈Z.outerLabels) :
    ∃ next : List (Edge (m+1+p)),Nonempty (Z.EarlyRun Z.hostGraph Z.internalDebits next) ∧
      next.Perm (E++order.flatMap (fun i => (table i).paid)) := by
  induction order generalizing E with
  | nil => exact ⟨E,⟨run⟩,by simp⟩
  | cons j tail ih =>
    have shape : ((table j).paid++tail.flatMap (fun i => (table i).paid)).Nodup := distinct
    obtain ⟨pre,⟨current⟩,eq⟩ := run.pay_native_cut_row Z (table j) (siteLive j)
      (fun _ h => fresh _ (List.mem_append_left _ h)) (outer j) heads
    have clear : ∀ e∈tail.flatMap (fun i => (table i).paid),e∉Z.internalDebits++pre := by
      intro e h hm
      have bill := (eq.append_left Z.internalDebits).mem_iff.mp hm
      rw [←List.append_assoc] at bill
      rcases List.mem_append.mp bill with past|this
      · exact fresh e (List.mem_append_right _ h) past
      · exact (List.nodup_append.mp shape).2.2 _ this _ h rfl
    obtain ⟨next,native,later⟩ := ih current (List.nodup_append.mp shape).2.1 clear
    have perm := later.trans (eq.append_right (tail.flatMap (fun i => (table i).paid)))
    exact ⟨next,native,by simpa only [List.flatMap_cons,List.append_assoc] using perm⟩

theorem EarlyRun.pay_actual_cyclic {E : List (Edge (m+1+p))}
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    {label : Fin c→Fin (m+1+p)} (cut : GroupCut A G' H old f label head sites jp)
    (siteLive : ∀ i j,sites i j∈old i)
    (outer : ∀ i u,u∈old i→(f i).image u∈Z.outerLabels)
    (heads : ∀ h,head h∈Z.outerLabels)
    (available : G'.edges⊆(debitForest Z.hostGraph (Z.internalDebits++E)).edges) :
    ∃ next : List (Edge (m+1+p)),Nonempty (Z.EarlyRun Z.hostGraph Z.internalDebits next) ∧
      next.Perm (E++(List.finRange c).flatMap (fun i => (cut.guest i).paid)) :=
  run.pay_cut_table Z cut.guest _ cut.disjoint
    (fun _ h => by
      obtain ⟨i,_,m⟩ := List.mem_flatMap.mp h
      exact (mem_debitForest.mp (available ((cut.guest i).available m))).2)
    siteLive outer heads

theorem EarlyRun.pay_actual_spread {E : List (Edge (m+1+p))}
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    {B : BipartiteCopies c c s} {label : Fin c→Fin (m+1+p)} {p0 : 0<p}
    (tape : NativeTape (G:=B) f label) (layers : PaidLayers B p)
    (cut : NativeSpreadCut (A:=G') tape layers head p0)
    (outer : ∀ i u,u∈old i→(f i).image u∈Z.outerLabels)
    (heads : ∀ h,head h∈Z.outerLabels)
    (available : G'.edges⊆(debitForest Z.hostGraph (Z.internalDebits++E)).edges) :
    ∃ next : List (Edge (m+1+p)),Nonempty (Z.EarlyRun Z.hostGraph Z.internalDebits next) ∧
      next.Perm (E++(List.finRange c).flatMap (fun i => (cut.guest i).paid)) :=
  run.pay_cut_table Z cut.guest _ cut.disjoint
    (fun _ h => by
      obtain ⟨i,_,m⟩ := List.mem_flatMap.mp h
      exact (mem_debitForest.mp (available ((cut.guest i).available m))).2)
    (fun i j => tape.ownerLive i (physicalCopy layers i j)) outer heads

end BHPT.SmallCore.Regular.Layout
