module
public import BHPT.AtomDecompATheavy
public import BHPT.AtomDecompASpaid

@[expose] public section

/-! Refuse terminal jobs in every guest whose roster contains
even one exceptional hub. Repetition in the skip list is paid
for literally, so no inverse counting assumption is required. -/
namespace BHPT.AtomPrep.PinMerge.RosterJointBook
open Binary Coins Nibble Decomp
variable {v g n a D : Nat} {b M : Rat} {P : LoadProfile v} {H : List (HubPlacement v g)}
    (L : RosterJointBook H n a b M P)

def badGuests : List (Fin g) :=
  L.pin.exceptional.flatMap fun z => (H.filter (fun h => decide (h.site=z))).map HubPlacement.guest

theorem few_bad (cap : ∀ x,(rosterIncidence H (.inl x)).length≤D) :
    L.badGuests.length≤a*D := by
  unfold badGuests
  apply Nat.le_trans (flatMap_length_bound _ _ D ?_) (Nat.mul_le_mul_right D L.pin.exceptional_bound)
  intro x _
  have u := cap x
  rw [rosterIncidence,List.length_map] at u
  rw [List.length_map]
  exact u

theorem healthy (regular : L.RegularSources) {h : HubPlacement v g}
    (m : h∈H) (i : Fin g) (same : h.guest=i) (good : i∉L.badGuests) :
    ∀ y,L.allowed (some h.site) y=true := by
  apply regular
  intro e
  exact good (List.mem_flatMap.mpr ⟨_,e,List.mem_map.mpr
    ⟨h,List.mem_filter.mpr ⟨m,decide_eq_true rfl⟩,same⟩⟩)

end BHPT.AtomPrep.PinMerge.RosterJointBook
