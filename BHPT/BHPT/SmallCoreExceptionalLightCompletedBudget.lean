module
public import BHPT.SmallCoreExceptionalLightCompletion

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted DiffuseOwner ExceptionalSelected ExceptionalSelected.Light HeavyDateRoster
variable {m t : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {trees : Family t} {A : Z.HeavyDateRoster trees} {cols : Fin 3→List (Fin (m+1+p))}
  {Q W : List (Fin (m+1+p))} (pairs : HeavyPairBook t (Fin (m+1+p)))

noncomputable def originalLightPair
    (row : Σ i, CompletedRow Z A cols Q W i) (x y : Fin (m+1+p)) : Nat :=
  if y∈(jobs Z A cols row.1).fullLive.map row.2.placed.image then
    forestLoad ((jobs Z A cols row.1).originalSelected.map
      (fun u=>(row.2.placed.image u,tipCount (trees row.1) u))) x else 0

theorem LightRun.paid_overlap_sum {I : List (Fin t)} {S U : Z.LightWorld (t:=t)}
    (run : Z.LightRun (jobs Z A cols) Q W I S U)
    (old : ∀ i,∀ u∈(jobs Z A cols i).old,(jobs Z A cols i).seed.image u∈Q→u∈(jobs Z A cols i).originalAux)
    (off : ∀ x∈W,x∉Q) (x y : Fin (m+1+p)) (yq : y∈Q) (apart : x≠y) :
    mass U.paidMarks (LightMark.pair x y)=mass S.paidMarks (LightMark.pair x y)+
      mass (run.completedRows Z pairs) (fun row=>originalLightPair Z row x y) := by
  induction run with
  | done => simp [completedRows,mass]
  | @step i I S U qBan wBan K B rest ih =>
    rw [ih,completedRows]
    let d := fun e : NamedEvent (trees i) (m+1+p)=>increment e.before x y e.label e.weight
    have e := B.original_overlap Z x y yq apart (old i) off
    have mark : mass (B.original.events.map (LightMark.fromDate i)) (LightMark.pair x y)=
        mass B.original.events d := by
      unfold mass
      rw [List.map_map]
      rfl
    change mass (S.paidMarks++B.original.events.map (LightMark.fromDate i)) (LightMark.pair x y)+_ = _
    rw [mass_append_exact,mark,Nat.add_assoc]
    change _ + (mass B.original.events d + _) = _ + (originalLightPair Z _ x y + _)
    rw [show mass B.original.events d=originalLightPair Z
      ⟨i,CompletedRow.ofPostNative Z A (S.postNative Z (jobs Z A cols) pairs i B)⟩ x y from e]
    rfl

end BHPT.SmallCore.Regular.Layout
