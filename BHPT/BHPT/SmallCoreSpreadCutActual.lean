module
public import BHPT.SmallCoreLargeResidual
public import BHPT.SmallCoreExceptionalNativeCutGroups

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected ExceptionalSpread
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
  (A : Z.NativeAuxTape)

private theorem spread_survives_active
    (active : p≤20*(spreadLabels Z A).length) :
    Z.actualSpreadLabels A=spreadLabels Z A := by
  apply List.filter_eq_self.mpr
  intro x hx
  simp only [Bool.not_eq_true',decide_eq_false_iff_not]
  intro ha
  unfold AuxMenu.assisted at ha
  rw [ite_eq_right (show ¬20*(spreadLabels Z A).length<p from Nat.not_lt.mpr active),
    List.append_nil] at ha
  split at ha
  · exact AuxKind.noConfusion (((A.M.in_group x .spread).mp hx).2.symm.trans
      ((A.M.in_group x .cyclic).mp ha).2)
  · exact List.not_mem_nil ha

local notation "Q" => (spreadLabels Z A)
local notation "Gst" => (fun i : Fin (List.length (spreadLabels Z A)) => Z.exceptionalFamily (List.get (spreadLabels Z A) i))

private theorem passive_not_in_spread {x : Fin (m+1+p)}
    (hx : x∈Z.exceptionPassive) : x∉Q++Z.restLabels := by
  intro bad
  rcases List.mem_append.mp bad with a|b
  · exact (List.nodup_append.mp (List.nodup_append.mp Z.exception_separate).1).2.2
      x (A.peel.remain ((A.M.in_group x .spread).mp a).1) x hx rfl
  · exact (List.nodup_append.mp Z.exception_separate).2.2 x (List.mem_append_right _ hx) x b rfl

/-- The original p-factor declares a concrete tip in each already
reached original tree. Realize and replay it on the very same extended
native chronology; the whole spread/passive cut is paid exactly once. -/
theorem pay_original_spread (S : Z.NativeSpreadProgram A)
    (active : p≤20*(Q).length) {E coreDelta : List (Edge (m+1+p))}
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (oldBill : E.Perm (A.last++coreDelta))
    (coreOff : ∀ e∈coreDelta,¬crossHits Q Z.exceptionPassive e)
    {live : (i : Fin (Q).length)→List (Fin ((Gst) i).order)}
    (f : (i : Fin (Q).length)→PartialEmbedding ((Gst) i).graph Z.hostGraph (live i))
    (outer : ∀ i u,u∈live i→(f i).image u∈Q++Z.restLabels)
    {b : Nat} {B : BipartiteCopies (Q).length (Q).length b}
    (tape : NativeTape (G:=B) f (Q).get) (layers : PaidLayers B p) :
    ∃ cut : NativeSpreadCut (A:=debitForest Z.hostGraph (Z.internalDebits++E))
        tape layers (cyclicHead (m:=m)) S.positive,
    ∃ next : List (Edge (m+1+p)),Nonempty (Z.EarlyRun Z.hostGraph Z.internalDebits next) ∧
      next.Perm (E++(List.finRange (Q).length).flatMap (fun i => (cut.guest i).paid)) ∧
      (∀ e,e∈(List.finRange (Q).length).flatMap (fun i => (cut.guest i).paid) ↔
        crossHits (Z.actualSpreadLabels A) Z.exceptionPassive e) := by
  let J := debitForest Z.hostGraph (Z.internalDebits++E)
  have sep (i : Fin (Q).length) (h : Fin p) : (Q).get i≠cyclicHead (m:=m) h := by
    intro eq
    exact Z.passive_not_in_spread A (Z.cyclicHead_mem h)
      (List.mem_append_left _ (eq ▸ List.get_mem _ _))
  have headInj : ∀ ⦃a b : Fin p⦄,cyclicHead (m:=m) a=cyclicHead (m:=m) b→a=b := by
    intro a b eq
    have h := congrArg (fun y : Fin (m+1+p) => y.val) eq
    change m+1+a.val=m+1+b.val at h
    exact Fin.ext (by omega)
  have labelInj : ∀ ⦃a b : Fin (Q).length⦄, (Q).get a=(Q).get b→a=b := by
    intro a b e
    exact Fin.ext (S.labelND.eq_of_getElem_eq a.isLt b.isLt e)
  have headOut (i : Fin (Q).length) (h : Fin p) :
      cyclicHead (m:=m) h∉(live i).map (f i).image := by
    intro hh
    obtain ⟨u,ul,eq⟩ := List.mem_map.mp hh
    exact Z.passive_not_in_spread A (Z.cyclicHead_mem h) (eq ▸ outer i u ul)
  have stateFresh (e : Edge (m+1+p)) (cut : crossHits Q Z.exceptionPassive e) :
      e∉Z.internalDebits++E := by
    intro paid
    have fact := (oldBill.append_left Z.internalDebits).mem_iff.mp paid
    rw [←List.append_assoc] at fact
    exact (List.mem_append.mp fact).elim ((mem_debitForest.mp (S.fresh e cut)).2)
      (fun hm => coreOff e hm cut)
  have present (i : Fin (Q).length) (h : Fin p) : J.Adj ((Q).get i) (cyclicHead (m:=m) h) := by
    have neq := sep i h
    apply debit_adj_of_fresh_name _ neq
    intro hit
    obtain ⟨e,em,name⟩ := List.mem_map.mp hit
    have ends := name_endpoints neq name
    exact stateFresh e ⟨⟨_,List.get_mem _ _,ends.1⟩,⟨_,Z.cyclicHead_mem h,ends.2⟩⟩ em
  obtain ⟨C⟩ := realize_native_spread (A:=J) tape layers cyclicHead S.positive
    headInj labelInj sep present headOut (fun _ h => (mem_debitForest.mp h).1)
  have geo (i : Fin (Q).length) (u) (h : u∈live i) : (f i).image u∈Z.outerLabels := by
    rcases List.mem_append.mp (outer i u h) with q|w
    · exact List.mem_append_left _ (List.mem_append_left _
        (A.peel.remain ((A.M.in_group _ .spread).mp q).1))
    · exact List.mem_append_right _ w
  have inOuter (h : Fin p) : cyclicHead (m:=m) h∈Z.outerLabels :=
    List.mem_append_left _ (List.mem_append_right _ (Z.cyclicHead_mem h))
  obtain ⟨next,trace,same⟩ := run.pay_actual_spread Z tape layers C geo inOuter (fun _ h => h)
  refine ⟨C,next,trace,same,?_⟩
  intro e
  rw [C.paidAll,spread_survives_active Z A active]
  constructor
  · rintro ⟨i,h,hi,hh⟩
    exact ⟨⟨_,List.get_mem _ _,hi⟩,⟨_,Z.cyclicHead_mem h,hh⟩⟩
  · rintro ⟨⟨x,xm,ex⟩,⟨y,ym,ey⟩⟩
    obtain ⟨i,rfl⟩ := List.get_of_mem xm
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ym
    exact ⟨i,j,ex,ey⟩

end BHPT.SmallCore.Regular.Layout
