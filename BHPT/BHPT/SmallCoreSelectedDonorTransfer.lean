module
public import BHPT.SmallCoreSelectedStamp
public import BHPT.SmallCoreExceptionalDonorOriginal

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected DiffuseOwner SpreadMarch
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
    {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
    (A : Z.NativeAuxTape)
theorem panel_off_donors (y : Fin (m+1+p)) (ym : y∈A.U++Z.exceptionPassive) : y∉Z.restLabels := by
  intro yw
  have inExceptional := (List.mem_append.mp ym).elim (fun h=>List.mem_append_left _ (A.peel.remain h))
    (List.mem_append_right Z.exceptionActive)
  exact (List.nodup_append.mp Z.exception_separate).2.2 y inExceptional y yw rfl

/-- A chronology's split into old donors and fixed auxiliaries does
not alter any originally measured charge. -/
theorem original_prepay {T : Tree} {w : Nat} {H : Graph w}
    {old : List (Fin T.order)} {f : PartialEmbedding T.graph H old}
    (D : HeavyOriginalDate T H old f) (W : List (Fin w))
    (donor : ∀ u∈D.donors,f.image u∈W) (aux : ∀ u∈D.aux,f.image u∉W)
    (cost : Fin T.order→Nat) :
    (prepay f W cost).Perm (D.donors.map (fun u=>(f.image u,cost u))) := by
  let test := fun u=>decide (f.image u∈W)
  have moved : (old.filter test).Perm ((D.donors++D.aux).filter test) :=
    (D.oldNames.symm.filter test)
  have dy : D.donors.filter test=D.donors :=
    List.filter_eq_self.mpr (fun u h=>decide_eq_true (donor u h))
  have an : D.aux.filter test=[] :=
    List.filter_eq_nil_iff.mpr (fun u h t=>aux u h (of_decide_eq_true t))
  rw [List.filter_append,dy,an,List.append_nil] at moved
  exact moved.map (fun u=>(f.image u,cost u))

end BHPT.SmallCore.Regular.Layout
