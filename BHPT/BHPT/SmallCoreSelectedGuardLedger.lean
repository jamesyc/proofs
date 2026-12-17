module
public import BHPT.SmallCoreSelectedPrefixPrimitive

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.AuxSnapshot
open Assisted
variable {T : Tree} {w : Nat} {H : Graph w} {old extra : List (Fin T.order)}
    {f : PartialEmbedding T.graph H old} {out : PartialEmbedding T.graph H (old++extra)}
    {arcs : DirectedSystem w} (P : PaidOriginal f arcs extra out)
    (keep : ∀ u∈old,out.image u=f.image u)

include P keep in
theorem original_loop : noLoops arcs := by
  intro a am eq
  have ar : a∈directed f P.rows := P.orientation ▸ am
  obtain ⟨r,rm,rfl⟩ := List.mem_map.mp ar
  have h := P.owner r rm
  have src : r.1.2∈extra := P.extraExact.symm ▸ List.mem_map.mpr ⟨r,rm,rfl⟩
  have same := out.injectiveOn (List.mem_append_left _ h.1) (List.mem_append_right _ src)
    ((keep _ h.1).trans (eq.trans (P.host r rm).symm))
  exact h.2.2 (same ▸ h.1)

end BHPT.SmallCore.ExceptionalSelected.AuxSnapshot

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
    {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
    (A : Z.NativeAuxTape)
variable (P : Z.LargePanelReceipt A.M)

private theorem debit_flat_map {α : Type} {w : Nat} (arcs : α→DirectedSystem w) (L : List α)
    (loop : ∀ a,noLoops (arcs a)) (nd : noLoops (L.flatMap arcs)) :
    orientedDebit (L.flatMap arcs) nd=L.flatMap (fun a=>orientedDebit (arcs a) (loop a)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change orientedDebit (arcs a++L.flatMap arcs) nd=_
    have l : noLoops (L.flatMap arcs) := fun x xm=>nd x (List.mem_append_right _ xm)
    rw [orientedDebit_append (loop a) l,ih l,List.flatMap_cons]

/-- Actual final guard cut contains the concatenation of the dated
original arc systems. The corresponding physical invoice is exact. -/
theorem LargePanelReceipt.date_arc_payment
    (initial : P.first.cut.arcs=[]) :
    let rows := P.executed.dates
    (rows.flatMap (fun a=>orientedDebit a.receipt.arcs
      (AuxSnapshot.original_loop a.receipt.original a.receipt.keep)))=P.last.cut.physical.paid := by
  dsimp only
  have same := P.executed.arcs_split.trans (by rw [initial,List.nil_append,←P.executed.date_arcs])
  rw [P.last.cut.exact]
  let loop : ∀ a : LargeStock.DatedJob Z (A:=Z.exceptionalFamily) (b:=coreBudget n R) (K:=10^50) (q:=A.U.length+Z.exceptionPassive.length) (z:=A.U.length) Z.exceptionPassive Z.restLabels,noLoops a.receipt.arcs :=
    fun a=>AuxSnapshot.original_loop a.receipt.original a.receipt.keep
  have transDebit {E D : DirectedSystem (m+1+p)} (h : E=D) (loopE : noLoops E) (loopD : noLoops D) :
      orientedDebit D loopD=orientedDebit E loopE := by cases h; rfl
  have translated := transDebit same P.last.cut.loop (same ▸ P.last.cut.loop)
  exact (debit_flat_map _ _ loop _).symm.trans translated

theorem LargePanelReceipt.real_guard_invoice
    (initial : P.first.cut.arcs=[]) :
    (P.executed.dates.flatMap (fun a=>(AuxSnapshot.of_original a.receipt.original a.receipt.keep).bill)).Perm
      P.last.cut.physical.paid := by
  let stamp (a : LargeStock.DatedJob Z (A:=Z.exceptionalFamily) (b:=coreBudget n R) (K:=10^50) (q:=A.U.length+Z.exceptionPassive.length) (z:=A.U.length) Z.exceptionPassive Z.restLabels) :=
    orientedDebit a.receipt.arcs (AuxSnapshot.original_loop a.receipt.original a.receipt.keep)
  have splice := LargePanelReceipt.date_arc_payment Z A P initial
  have allND : (P.executed.dates.flatMap stamp).Nodup := splice.symm ▸ P.last.cut.physical.disjoint
  have one (a) (am : a∈P.executed.dates) : (stamp a).Nodup := (List.pairwise_flatMap.mp allND).1 a am
  have transfer (L : List (LargeStock.DatedJob Z (A:=Z.exceptionalFamily) (b:=coreBudget n R) (K:=10^50) (q:=A.U.length+Z.exceptionPassive.length) (z:=A.U.length) Z.exceptionPassive Z.restLabels)) (sub : L⊆P.executed.dates) :
      (L.flatMap (fun a=>(AuxSnapshot.of_original a.receipt.original a.receipt.keep).bill)).Perm
        (L.flatMap stamp) := by
    induction L with
    | nil => exact .nil
    | cons a R ih =>
      exact (AuxSnapshot.paid_original_suffix_exact a.receipt.original a.receipt.keep _ (one a (sub List.mem_cons_self))).append
        (ih (fun _ hm=>sub (List.mem_cons_of_mem _ hm)))
  exact (transfer _ (List.Subset.refl _)).trans (by rw [splice])

end BHPT.SmallCore.Regular.Layout
