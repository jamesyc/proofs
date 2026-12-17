module
public import BHPT.AtomDecompAYslot
public import BHPT.TerminalPaidResidual
public import BHPT.TerminalRepairTransfer

@[expose] public section

/-! A column of the printed terminal permissions can lose at most
one entry per original scaffold incidence there. This bound uses
the actual skeleton chronology, not a separately sampled history. -/
namespace BHPT.AtomPrep.PinMerge
variable {v g : Nat} {T : List (HubPlacement v g)} {schedule : List (Fin g)}
    {P : SkeletonPlan T schedule} {A B : List (HubPlacement v g)}

theorem SkeletonRun.closes_cap {todo} (run : SkeletonRun P todo A B)
    (holds : ∀ y,(hostGuests A y).length≤P.cap) :
    ∀ y,(hostGuests B y).length≤P.cap := by
  induction run with
  | nil => exact holds
  | cons _ pass _ ih =>
    have ne := (allowed_skeleton_rules pass).2.2.2.2.2.2
    exact ih (host_cap_preserved _ _ _ P.cap holds ne)

end BHPT.AtomPrep.PinMerge

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge TerminalMoments
variable {g v K : Nat} {F : Family g} {U : AtomDecomposition F K}
    (A : U.Scaffold v)

def columnCap := A.bound.fixedDegree+A.bound.cap

theorem column_bound (x : Fin v) :
    (rosterIncidence (A.hub++A.skel) (.inl x)).length≤A.columnCap := by
  have h := A.skelRun.closes_cap (fun y => Nat.zero_le _) x
  have b := A.bound.fixedRoom (.inl x)
  rw [host_guests_card] at h
  simp only [rosterIncidence,List.filter_append,List.length_map,List.length_append] at b h ⊢
  exact Nat.add_le_add b h

def occupiedBy (x : Fin v) :=
  (List.finRange g).filter fun i => decide (x∈A.occupied i)

theorem occupied_at (x : Fin v) : (A.occupiedBy x).length≤A.columnCap := by
  apply Nat.le_trans _ (A.column_bound x)
  have d : ((A.occupiedBy x).map (Sum.inr : Fin g→Name v g)).Nodup :=
    List.Pairwise.map _ (fun _ _ ne e => ne (Sum.inr.inj e)) ((List.nodup_finRange _).filter _)
  rw [←List.length_map (f:=(Sum.inr : Fin g→Name v g))]
  apply d.length_le_of_subset
  intro p m
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp m
  have mem : x∈A.occupied i := of_decide_eq_true (List.mem_filter.mp h).2
  obtain ⟨u,k,rfl⟩ := List.mem_map.mp mem
  exact roster_incidence_coverage _ (A.home_all k)

end BHPT.AtomPrep.AtomDecomposition.Scaffold
