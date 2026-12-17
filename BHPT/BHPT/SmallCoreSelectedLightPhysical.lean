module
public import BHPT.SmallCoreExceptionalLightPhysicalOffer
public import BHPT.SmallCoreSelectedJointBalance

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalCyclic DiffuseOwner ExceptionalSelected SpreadMarch BalancedSchedule

variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
    {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
    (A : Z.NativeAuxTape)
local notation "N" => (m+1+p)
local notation "q₀" => (A.U.length+Z.exceptionPassive.length)

namespace SelectedInputFamily
variable (V : Z.SelectedInputFamily A)
local notation "K" => (A.U.length)
local notation "U" => A.U
local notation "W" => Z.restLabels
local notation "Ix" => (Fin A.U.length)
local notation "T" => (fun i : Fin A.U.length => Z.exceptionalFamily (A.U.get i))
local notation "J" => (10^33:Nat)

theorem light_physical (shape : p<8*A.U.length) (P : V.Prices Z A) (big : 1000000≤K)
    (paint : (i : Ix)→Fin ((T) i).order→Fin 3) :
    HeavyDateRoster.LightPhysicalScales Z (V.roster Z A paint)
      (C:=cells Z A) (Q:=U) («W»:=W) K (V.lightIds Z A) := by
  obtain ⟨nd,sub,room,_⟩ := physical_cells Z A
  refine ⟨big,nd,sub,room,fun i _=>V.light_injection Z A shape P i,?_,fun i _=>P.outer Z A V i,
    fun i _=>V.donorAncestors i,fun i _=>V.to_move Z A shape i,?_,
    fun i _=>(V.site_mass Z A shape i).2,fun i _=>P.roster_total Z A V shape i⟩
  · intro y hy
    rcases List.mem_append.mp hy with a|b
    · exact (active_geometry Z A.peel).2.1 (List.mem_append_left _ a)
    exact List.mem_append_right _ b
  intro i _ u um
  have here := ((V.row i).date.sampled_todo.append_right (V.row i).date.aux).mem_iff.mp um
  exact ((A.M.original _ (List.get_mem _ i)).bounds u ((V.row i).source here)).1

end SelectedInputFamily
end BHPT.SmallCore.Regular.Layout
