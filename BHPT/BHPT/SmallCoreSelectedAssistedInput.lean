module
public import BHPT.SmallCoreSelectedSpreadInput
public import BHPT.SmallCoreAssistedLargeConcrete

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.AuxSnapshot
open Assisted DiffuseOwner
variable {T : Tree} {w : Nat} {H : Graph w} {old extra : List (Fin T.order)}
    {f : PartialEmbedding T.graph H old} {out : PartialEmbedding T.graph H (old++extra)}
    {B : DirectedSystem w} (P : PaidOriginal f B extra out)
    (keep : ∀ u∈old,out.image u=f.image u)

/-- A typed snapshot reads the original paid leaf registry verbatim. -/
def of_original : AuxSnapshot f.overComplete where
  tips := extra
  paidAt := out.overComplete
  preserved := keep
  tipND := P.extraExact.symm ▸ P.distinct
  leaves := by
    intro u um
    rw [P.extraExact] at um
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp um
    exact ⟨r.1.1,(P.owner r mem).1,(P.owner r mem).2.1⟩
  new := by
    intro u um
    rw [P.extraExact] at um
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp um
    exact (P.owner r mem).2.2
  bill := out.payment (PartialEmbedding.resumeOwner old)
  billExact := .refl _

end BHPT.SmallCore.ExceptionalSelected.AuxSnapshot

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected ExceptionalSelected.LargeAssistedSource DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
    {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

namespace LargeStock.Run
variable {Q C W : List (Fin (m+1+p))} {b K q z : Nat} {A : Fin (m+1+p)→Tree}
    {M : Z.LargeRates Q C W b K}
    {done : List (Fin (m+1+p))} {jobs : List (LargeGuest A p K n b q z)}
    {first : Z.LargeStock M done jobs} {last : Z.LargeStock (A:=A) (q:=q) (z:=z) M C []}

theorem date_jobs (trace : LargeStock.Run Z M first last) :
    trace.dates.map (fun a=>a.job)=jobs := by
  induction trace with
  | finish => rfl
  | add prior pay next core arcs book rest ih => simp only [dates,List.map_cons,ih]

end LargeStock.Run

variable (A : Z.NativeAuxTape) (B : Z.AuxPrefixBook A.M A.pre A.peelPaid)

include B in
theorem assisted_native_selected {x : Fin (m+1+p)} (hx : x∈A.M.assisted) (hU : x∈A.U) :
    ∃ Q : NativeSelectedInput (m:=A.U.length) (A.M.original x hU) Z.hostGraph,
      (∀ u∈Q.earlier.tips,Q.earlier.paidAt.image u∈Z.exceptionPassive) ∧
      (∀ u∈Q.date.donors,Q.core.image u∈Z.restLabels) ∧ Q.date.VisibleAux 4 := by
  rcases B.fromRun with ⟨none,_,_⟩|⟨P,_,_,origin,_,_⟩
  · rw [none] at hx
    exact False.elim (List.not_mem_nil hx)
  have names := (P.executed.names).trans P.ids
  obtain ⟨a,am,id⟩ := List.mem_map.mp (names.symm ▸ hx)
  subst x
  have roster : a.job∈P.roster :=
    P.executed.date_jobs Z ▸ List.mem_map.mpr ⟨a,am,rfl⟩
  obtain ⟨aU,chosen⟩ := origin a.job roster
  let X := a.job.source
  let core := a.receipt.core.overComplete
  let date := X.heavy_date core
  let snap := AuxSnapshot.of_original a.receipt.original a.receipt.keep
  have support : (date.selected++date.aux)⊆a.job.eligible.roster := by
    intro u hm
    apply X.source
    change u∈X.selected++(X.fixed++X.main.centers) at hm
    exact (show u∈X.fixed++(X.main.centers++X.selected) from
      by simpa only [List.append_assoc] using (List.perm_append_comm.mem_iff.mp hm :
        u∈(X.fixed++X.main.centers)++X.selected))
  have auxLegal (t : Fin (Z.exceptionalFamily a.job.id).order) (tm : t∈snap.tips) :
      ∃ u∈date.aux,t∈withheldLeaves (Z.exceptionalFamily a.job.id).graph u := by
    change t∈a.receipt.extra at tm
    rw [a.receipt.original.extraExact] at tm
    obtain ⟨row,rm,rfl⟩ := List.mem_map.mp tm
    have own := a.receipt.original.owner row rm
    have arc : (a.receipt.core.image row.1.1,row.2)∈a.receipt.arcs := by
      rw [a.receipt.original.orientation,directed]
      exact List.mem_map.mpr ⟨row,rm,rfl⟩
    have spent : (a.receipt.core.image row.1.1,row.2)∈P.last.cut.arcs := by
      rw [P.executed.arcs_split,←P.executed.date_arcs]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,am,arc⟩)
    have tail := P.last.cut.tails _ spent
    have nonDonor : a.receipt.core.image row.1.1∉Z.restLabels := by
      intro rest
      have bad := P.rates.outsideW _ rest
      exact bad (by simpa using tail)
    exact ⟨row.1.1,(X.main_or_donor _ own.1).resolve_right
      (fun h=>nonDonor (a.receipt.donorPlaced _ h)),own.2.1⟩
  have timed : ∀ u∈date.donors,core.image u∈Z.restLabels := by
    intro u um
    have h := Hall.mem_without.mp um
    exact a.receipt.donorPlaced u ((X.main_or_donor u h.1).resolve_left h.2)
  have found : ∃ Q : NativeSelectedInput (m:=A.U.length) a.job.eligible Z.hostGraph,
      (∀ u∈Q.earlier.tips,Q.earlier.paidAt.image u∈Z.exceptionPassive) ∧
      (∀ u∈Q.date.donors,Q.core.image u∈Z.restLabels) ∧ Q.date.VisibleAux 4 :=
    ⟨⟨_,core,date,snap,auxLegal,support,X.selectedWeight.1,X.selectedWeight.2⟩,
      a.receipt.headPlaced,timed,X.heavy_date_visible core⟩
  rw [chosen] at found
  exact found

end BHPT.SmallCore.Regular.Layout
