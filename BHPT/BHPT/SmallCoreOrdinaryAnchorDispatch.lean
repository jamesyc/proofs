module
public import BHPT.SmallCoreOrdinarySmallPrice

@[expose] public section

/-! One explicit finite threshold covers both anchor scales. The only
adaptive exposure hypotheses are now actual physical legality, local
availability and the drift ratio, not a probability estimate. -/
namespace BHPT.SmallCore
open SlotJoin ForestRun

namespace OrdinarySlots
variable {G : Tree} {K r : Nat} (S : OrdinarySlots G K r)

theorem select_anchor_dispatch {H : Graph w} (p : Nat) (pBig : 10^16≤p) (rp : r≤p) (large : p/3<r)
    (R : List (Edge w)) (same : R.length=r) (rn : R.Nodup)
    (matching : physicalMatching R) (available : R⊆H.edges)
    (forest : List (Fin G.order)) (fn : forest.Nodup) (anchor : Fin G.order)
    (low : ∀ x∈forest,x∈S.outside) (apart : ∀ x∈forest,x≠anchor)
    (anchorOutside : anchor∈S.outside)
    (miss : Fin w→List (Fin w)) (run : ForestRun w forest.length)
    (floor : Nat) (floorPos : 0<floor) (enough : run.enough floor)
    (β : Rat) (β0 : 0≤β)
    (j : Nat) (cap : (2*K)*j≤p/25)

    (hit : ∀ y∈vertices R,((miss y).length:Rat)/(floor:Rat)≤β)
    (top : ∀ x∈forest,contactCount G (vertices S.slots) x≤(anchorSlots G S.slots anchor).length)
    (budget : ((2*K : Nat):Rat)*β≤1/1000000000000) (K0 : 0<K) :
    ∃ tr,run.Reached tr ∧ ∀ A : S.ForestTrace H R forest miss j tr,Nonempty (S.Installed A.place R) := by
  let h := (anchorSlots G S.slots anchor).length
  have p0 : 0<p := by omega
  have β1 : β≤1 := by
    have high := Rat.natCast_le_natCast.mpr (show 1≤2*K by omega)
    have q := Rat.mul_le_mul_of_nonneg_right high β0
    change (1:Rat)*β≤((2*K : Nat):Rat)*β at q
    rw [Rat.one_mul] at q
    grind
  by_cases big : p≤h*h
  · have h0 : 0<h := by
      apply Nat.pos_of_ne_zero
      intro hz
      rw [hz,Nat.zero_mul] at big
      omega
    exact S.select_large_anchor_dyadic p p0 rp large R same rn matching available forest fn anchor
      low apart anchorOutside miss run floor floorPos enough β β0 β1 j cap hit h0 top budget
      (ordinary_big_dyadic_guard p h pBig big)
  · by_cases empty : h=0
    · refine S.select_small_anchor_dyadic p pBig rp large R same rn matching available forest fn
        miss run floor floorPos enough β β0 j cap hit K0 1 (by decide) (by omega) ?_ budget
      intro x hx
      exact Nat.le_trans (top x hx) (by change h≤1; omega)
    · exact S.select_small_anchor_dyadic p pBig rp large R same rn matching available forest fn
        miss run floor floorPos enough β β0 j cap hit K0 h (Nat.pos_of_ne_zero empty)
        (Nat.le_of_lt (Nat.lt_of_not_ge big)) top budget


theorem anchor_dispatch {H : Graph w} (p : Nat) (pBig : 10^16≤p) (rp : r≤p) (large : p/3<r)
    (R : List (Edge w)) (same : R.length=r) (rn : R.Nodup)
    (matching : physicalMatching R) (available : R⊆H.edges)
    (forest : List (Fin G.order)) (fn : forest.Nodup) (anchor : Fin G.order)
    (low : ∀ x∈forest,x∈S.outside) (apart : ∀ x∈forest,x≠anchor)
    (anchorOutside : anchor∈S.outside)
    (miss : Fin w→List (Fin w)) (run : ForestRun w forest.length)
    (floor : Nat) (floorPos : 0<floor) (enough : run.enough floor)
    (β : Rat) (β0 : 0≤β)
    (j : Nat) (cap : (2*K)*j≤p/25)
    (real : ∀ tr,run.Reached tr → Nonempty (S.ForestTrace H R forest miss j tr))
    (hit : ∀ y∈vertices R,((miss y).length:Rat)/(floor:Rat)≤β)
    (top : ∀ x∈forest,contactCount G (vertices S.slots) x≤(anchorSlots G S.slots anchor).length)
    (budget : ((2*K : Nat):Rat)*β≤1/1000000000000) (K0 : 0<K) :
    ∃ tr,run.Reached tr ∧ ∃ A : S.ForestTrace H R forest miss j tr,Nonempty (S.Installed A.place R) := by
  exact S.use_selected (S.select_anchor_dispatch p pBig rp large R same rn matching available
    forest fn anchor low apart anchorOutside miss run floor floorPos enough β β0 j cap hit top budget K0) real

end OrdinarySlots
end BHPT.SmallCore
