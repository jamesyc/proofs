module
public import BHPT.SmallCoreSelectedNamedGeometry
public import BHPT.SmallCoreExceptionalLightOccupation

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout.NamedSelectedPrefix
open Assisted ExceptionalSelected
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n p : Nat} {β : Rat} {qual : Fin (m+1)→Bool}
  (Z : Layout G F D n Paper.R Paper.δ β p qual) (A : Z.NativeAuxTape) (P : Z.NamedSelectedPrefix A)
local notation "N" => (m+1+p)
local notation "K" => A.U.length
local notation "V" => (P.family Z A)
local notation "C" => (SelectedInputFamily.cells Z A)

open HeavyDateRoster BalancedSchedule DiffuseOwner SpreadMarch
theorem light_aux_bill (paint : ∀ i : Fin K,Fin (Z.exceptionalFamily (A.U.get i)).order→Fin 3)
    (x : Fin N) (_hx : x∈A.U) :
    mass ((V).lightIds Z A) (fun i=>original_aux_bill Z (jobs Z ((V).roster Z A paint) C i) x)≤10^33*K := by
  have h := (P.prices Z A).col x
  rw [forestLoad,mass_flat] at h
  apply Nat.le_trans (SelectedInputFamily.mass_sublist (List.filter_sublist) _)
  apply Nat.le_trans _ h
  apply DegreeLedger.sum_map_le
  intro i _
  change mass ((V).row i).date.aux (fun u=>if ((V).row i).core.image u=x then
    tipCount (Z.exceptionalFamily (A.U.get i)) u else 0)≤
    mass (((V).row i).date.aux.map (fun u=>(((V).row i).core.image u,tipCount (Z.exceptionalFamily (A.U.get i)) u)))
      (fun e=>if e.1=x then e.2 else 0)
  rw [mass,mass,List.map_map]
  exact Nat.le_refl _
end BHPT.SmallCore.Regular.Layout.NamedSelectedPrefix
