module
public import BHPT.SolPinDirectionIdeal

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkHubOffer
open Coins Nibble PinColor PinSample Binary TerminalMoments
variable {v g c : Nat} {H : List (HubPlacement v g)}
    {P : BulkPaint v g c} (O : BulkHubOffer P H)

theorem guarded_signed_difference (old : List (Edge v)) (sk : Fin g→List (Fin v))
    (Z : List (Fin v)) (r D₀ : Nat) (degree : ∀ x,(rosterIncidence H x).length≤D₀)
    (mask : O.mask=actualPinMask H old sk Z r) (M : Rat) (M0 : 0≤M)
    (face : ∀ x y,Box (O.profile x y) M) (pinCap : ∀ h∈H,h.pins≤v)
    (b : {h // h∈H}→Rat) (bound : ∀ h,Box (b h) 1) (y : Fin v) :
    Box ((H.attach.map fun h=>b h*rosterBase O.profile h.val y).sum-
        (H.attach.map fun h=>b h*targetCredit O.mask (rosterBase O.profile) h.val y).sum)
      (BulkHubOffer.incomingGuardFee old sk Z r D₀ M y) := by
  let b₀ := rosterBase (g:=g) O.profile
  let sel := fun h : HubPlacement v g => !(O.mask h y)
  have baseBound (h : {h // h∈H}) : Box (b₀ h.val y) M := by
    have v0 := Rat.natCast_pos.mpr O.order
    have m0 : 0≤(v:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr v0)
    have up := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (pinCap h.val h.property)) m0
    rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt v0)] at up
    have b : Box ((h.val.pins:Rat)*(v:Rat)⁻¹) 1 := ⟨by
      exact Rat.le_trans (by decide) (Rat.mul_nonneg Rat.natCast_nonneg m0),up⟩
    have k := (face h.val.site y).mul b
    rw [Rat.mul_one] at k
    have eq : O.profile h.val.site y*((h.val.pins:Rat)*(v:Rat)⁻¹)=b₀ h.val y := by
      simp only [b₀,rosterBase]; grind
    rwa [eq] at k
  have row (h : {h // h∈H}) (_ : h∈H.attach) :
      Box (b h*b₀ h.val y-b h*targetCredit O.mask b₀ h.val y) (if sel h.val then M else 0) := by
    by_cases e : O.mask h.val y=true
    · have no : h.val.site≠y := by
        intro eq
        rw [mask] at e
        exact (of_decide_eq_true e) (List.mem_cons.mpr (.inl eq.symm))
      simp only [targetCredit,e,and_true,sel,Bool.not_true,Bool.false_eq_true,ite_false]
      exact ⟨by grind,by grind⟩
    · have f : O.mask h.val y=false := by cases k : O.mask h.val y <;> simp_all
      simp only [targetCredit,f,Bool.false_eq_true,and_false,ite_false,sel,Bool.not_false,ite_true,
        Rat.mul_zero]
      have q := (bound h).mul (baseBound h)
      have e : b h*b₀ h.val y-0=b h*b₀ h.val y := by grind
      rw [e]
      simpa only [Rat.one_mul] using q
  have E := sum_box H.attach _ _ row
  rw [rat_sum_map_sub,List.attach_map_val (f:=fun h=>if sel h then M else 0),
    ←sum_filter_as_ite,rat_sum_const] at E
  have size := Rat.natCast_le_natCast.mpr (PinColumnGuard.omitted_size H old sk Z r D₀ degree y O.unique)
  rw [←mask] at size
  unfold incomingGuardFee
  rw [Rat.mul_comm M _]
  exact E.weaken (Rat.mul_le_mul_of_nonneg_right size M0)

end BHPT.AtomPrep.PinMerge.BulkHubOffer

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Coins Nibble PinMerge PinColor PinSample Binary TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (O : BulkHubOffer (T.colors.bulkPaint t scale protect) A.hub)

theorem direction_pin_guarded (a : Rat) (a0 : 0<a) (a1 : a≤C.leaf) (y z : Fin v)
    (old : List (Edge v)) (sk : Fin g→List (Fin v))
    (Z : List (Fin v)) (r D₀ : Nat) (degree : ∀ x,(rosterIncidence A.hub x).length≤D₀)
    (mask : O.mask=actualPinMask A.hub old sk Z r) (profile : O.profile=J.book.pin.O)
    (M : Rat) (M0 : 0≤M) (face : ∀ x y,Box (O.profile x y) M)
    (pinCap : ∀ h∈A.hub,h.pins≤v) :
    Box (J.pinGoal (T.dMean a y z)-T.guardedDirection t scale protect a O y z)
      (BulkHubOffer.incomingGuardFee old sk Z r D₀ M y) := by
  rw [T.direction_pin_ideal,←profile]
  exact O.guarded_signed_difference old sk Z r D₀ degree mask M M0 face pinCap _ (fun h=>by
    have h' := (T.direction_pin_average_unit a a0 a1 y z h).mul
      (TailProbe.seat_aim_unit T.colors h.val.guest z)
    rwa [Rat.mul_one] at h') y

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
