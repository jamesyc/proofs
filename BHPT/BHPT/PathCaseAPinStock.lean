module
public import BHPT.PathCaseAP1Volume
public import BHPT.AtomDecompAIpins

@[expose] public section

/-! Roster pin counts and the aggregate P1 unpinned stock come from
the same immutable original pin inventory, across all guest rows. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Coins Nibble Binary Decomp PinMerge PinColor
variable {v g K : Nat} {F : Family g} {U : AtomDecomposition F K}

theorem pin_roster_exact (A : U.Scaffold v) :
    (A.hub.map HubPlacement.pins).sum=U.pinMass := by
  have e : ((List.finRange g).map (guestPinLoad A.hub)).sum=U.pinMass := by
    unfold AtomDecomposition.pinMass Series
    simp only [List.finRange,List.map_ofFn,Function.comp_def]
    congr 1
    exact congrArg List.ofFn (funext A.quota)
  apply Rat.natCast_inj.mp
  rw [←e]
  simp only [cast_sum_nat,List.map_map,Function.comp_def,guestPinLoad]
  rw [rat_sum_map_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  have h := (AtomDecomposition.Lens.one_site _ (List.nodup_finRange _) (List.mem_finRange b.guest)
     (fun _ => (b.pins:Rat))).symm
  rw [h]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  by_cases t : i=b.guest
  · simp [t]
  · simp [t,Ne.symm t]

end BHPT.AtomPrep.AtomDecomposition.Scaffold

namespace BHPT.AtomPrep.Parity
open Coins Nibble Binary Decomp PinMerge PathCase
variable {g n K w l c j u : Nat} {F : Family g} {B : (i : Fin g)→BarePacking (F i)}

theorem Deck.volume_pin_stock (L : Deck B c n j u) {C : Plans L.source}
    (s : NormalStock n F) (stock : hostBudget n≤162*c*bareStock F B)
    (small : 32768*c*j≤hostOrder n) {bad} {J : Groups g}
    (use : L.Use bad J) (counts : L.Quotas J C)
    (S : Program L.batch K w l (hostOrder n)) (high : 2≤baseCut w K (hostOrder n))
    (A : S.D.Scaffold (hostOrder n)) :
    (L.volume s stock small use counts S high).unpinned+(A.hub.map HubPlacement.pins).sum=hostBudget n := by
  have a := A.pin_roster_exact
  have b := (L.volume s stock small use counts S high).remains
  change 0<hostBudget n-S.D.pinMass at b
  rw [a]
  exact Nat.sub_add_cancel (by omega)

end BHPT.AtomPrep.Parity
