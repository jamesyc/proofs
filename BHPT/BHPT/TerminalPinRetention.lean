module
public import BHPT.TerminalPinGuardColumn

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Binary Coins Nibble PinColor
variable {v g c : Nat} {H : List (HubPlacement v g)} {P : BulkPaint v g c}
variable (A : BulkHubOffer P H)

namespace BulkHubOffer

theorem incoming_mask_loss (old : List (Edge v)) (sk : Fin g→List (Fin v))
    (Z : List (Fin v)) (r D : Nat) (deg : ∀ x,(rosterIncidence H x).length≤D) (y : Fin v)
    (mask : A.mask=actualPinMask H old sk Z r) (M : Rat) (M0 : 0≤M)
    (face : ∀ x y,Box (A.profile x y) M) (pinCap : ∀ h∈H,h.pins≤v) :
    Box (A.incomingIdeal y-A.incomingMasked y)
      (M*((D*(1+(oldNeighbors old y).length+(PinColumnGuard.skeletonRows sk y).length+
        (D+1)^r+Z.length*D):Nat):Rat)) := by
  let gone (h : HubPlacement v g) := !(A.mask h y)
  have plus h (hm : h∈H) : Box (rosterBase A.profile h y) M := by
    have v0 := Rat.natCast_pos.mpr A.order
    have m0 : 0≤(v:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr v0)
    have p0 := Rat.mul_nonneg (Rat.natCast_nonneg (a:=h.pins)) m0
    have p1 : (h.pins:Rat)*(v:Rat)⁻¹≤1 := by
      have r := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (pinCap h hm)) m0
      rwa [Rat.mul_inv_cancel _ (Rat.ne_of_gt v0)] at r
    have price : Box ((h.pins:Rat)*(v:Rat)⁻¹) 1 := ⟨by grind,p1⟩
    have t := (face h.site y).mul price
    rw [Rat.mul_one] at t
    have e : A.profile h.site y*((h.pins:Rat)*(v:Rat)⁻¹)=rosterBase A.profile h y := by
      unfold rosterBase
      grind
    rwa [e] at t
  have row h (hm : h∈H) :
      Box (rosterBase A.profile h y-targetCredit A.mask (rosterBase A.profile) h y)
        (if gone h then M else 0) := by
    by_cases e : A.mask h y=true
    · have no : h.site≠y := by
        intro same
        have q := e
        rw [mask] at q
        exact (of_decide_eq_true q) (List.mem_cons.mpr (.inl same.symm))
      simp only [targetCredit,e,and_true,gone,Bool.not_true,Bool.false_eq_true,ite_false]
      exact ⟨by grind,by grind⟩
    · have f : A.mask h y=false := by cases k : A.mask h y <;> simp_all
      simp only [targetCredit,f,Bool.false_eq_true,and_false,ite_false,gone,Bool.not_false,ite_true]
      have b := plus h hm
      exact ⟨by have q:=b.1; grind,by have q:=b.2; grind⟩
  have b := sum_box H _ _ row
  rw [rat_sum_map_sub,←sum_filter_as_ite,rat_sum_const] at b
  change Box (A.incomingIdeal y-A.incomingMasked y) _ at b
  have e := Rat.natCast_le_natCast.mpr (PinColumnGuard.omitted_size H old sk Z r D deg y A.unique)
  rw [←mask] at e
  have q := Rat.mul_le_mul_of_nonneg_right e M0
  rw [Rat.mul_comm M _]
  exact b.weaken q


end BulkHubOffer
end BHPT.AtomPrep.PinMerge
