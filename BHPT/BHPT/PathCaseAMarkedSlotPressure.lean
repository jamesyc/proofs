module
public import BHPT.PathCaseAMarkedSeatStock
public import BHPT.PathCaseANormalHeadroom

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary PinColor AtomDecomposition
variable {v g K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g→Nat} {N : NativeBank v g} {C : PColorScale}
    (T : PColorTargets N C) (n : Nat) (scale : N.scale=inflationPair C.physicalKeep C.slotKeep C.ζ)
    (B : BulkBoard R v 5) (M : B.Changes)
    (paint : B.paint=T.bulkPaint n scale) (ink : B.ink=SColorScale.ink)

include paint ink in
theorem path_marked_occupation (live : B.Current M)
    (loose : ∀ a,(B.cell a).Loose (M a)) (early : B.Earlier)
    (cost : D.Costed w v limit) (v0 : 0<v)
    (plan : SeatPlan R v) (rate : B.p=plan.p)
    (laws : ∀ a,(B.cell a).source=plan.law a)
    (mark : Fin D.jobs.length→Nat→Bool) (exactMark : ∀ a x,B.tagged M a x=mark a x.val)
    (targets : T.ordinary=plan.pathIdealDensity mark)
    (i : Fin g) (y : Fin v) (within : (F i).order≤v) (e : Rat)
    (row : (B.census i y (B.ordinaryCoefficient M) (B.ordinary_coefficient_good M)).Banked e)
    (room : B.debit (B.census i y (B.ordinaryCoefficient M) (B.ordinary_coefficient_good M)) e+
      2*B.pathRoleError*B.pathSlotWidth i≤(v:Rat)*(C.κ/20)) :
    B.occupation M i y≤1 := by
  let d := T.ordinary i y+C.κ/20
  have c : 0<C.κ/20 := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
  have d0 : 0<d := by unfold d; have r := T.ordinary_nonneg i y; grind
  have d1 : d≤1 := by
    unfold d
    have h := T.combined i y
    have j := nativePinMass_nonnegative N (guestSlotPort i y)
    have k := C.slotRoom
    have s := C.σ0
    have ζ := C.ζ0
    have r := C.r0
    grind
  have pos : 0<B.paint.density (guestSlotPort i y,B.ink.ordinarySlot) := by
    rw [paint,ink,T.color_density,T.slot_colors]
    exact d0
  have h := B.path_slot_paid_signed M loose early cost i y within e pos row
  rw [B.path_slot_target_exact M plan rate laws mark exactMark v0,←targets] at h
  have C0 := Rat.le_of_lt c
  have margin : C.κ/20≤(C.κ/20)/d := by
    apply Rat.le_of_mul_le_mul_right _ d0
    rw [Rat.div_mul_cancel (Rat.ne_of_gt d0)]
    have t := Rat.mul_le_mul_of_nonneg_left d1 C0
    rwa [Rat.mul_one] at t
  have m := Rat.mul_le_mul_of_nonneg_left margin (Rat.natCast_nonneg (a:=v))
  have head := T.path_normal_site_headroom n scale B.status B.tape i y
  rw [←ink,←paint] at head
  change _≤(v:Rat)*(1-(C.κ/20)/d) at head
  have q := (B.path_slot_quote M live i y).2
  rw [B.path_slot_rejoin M loose i y] at q
  unfold BulkBoard.pathSlotDebit at h
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr v0)
  rw [Rat.mul_comm _ (v:Rat),Rat.one_mul]
  grind

end BHPT.AtomPrep.PinMerge
