module
public import BHPT.SolPinSlotIdeal
public import BHPT.SolPinSlotRounding

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Coins Nibble PinMerge PinColor PinSample Binary TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (a : Rat) (a0 : 0<a) (a1 : a≤C.leaf)
    (O : BulkHubOffer (T.colors.bulkPaint t scale protect) A.hub)

include a0 a1 in
theorem slot_pin_guarded (i : Fin g) (z : Fin v)
    (profile : O.profile=J.book.pin.O) (M b loop : Rat)
    (M0 : 0≤M) (b0 : 0≤b) (l0 : 0≤loop)
    (profileBox : ∀ x y,Box (O.profile x y) M)
    (bias : ∀ y,y≠z→Box (TipPlan.density T.colors (y,z)-T.pinnedSlotDensity t scale protect y z) b)
    (diag : Box (TipPlan.density T.colors (z,z)) loop)
    (color : ∀ y,Box (T.pinnedSlotDensity t scale protect y z) 1)
    (reject : Nat) (deny : ∀ h∈A.hub,anchorReject (O.mask h)≤reject)
    (self : ∀ h∈A.hub,O.mask h h.site=false) :
    Box (J.pinGoal (T.sMean a i z)-T.guardedSlot t scale protect a O i z)
      (M*(b*(v:Rat)+loop+(reject:Rat))) := by
  rw [T.slot_pin_ideal a i z,←profile]
  unfold guardedSlot slotPinPairs
  rw [bulk_sum_flat,bulk_sum_flat]
  simp only [List.map_map,Function.comp_def]
  let f (h : A.HostHub) (y : Fin v) := T.slotPinAverage a i z h y
  let c (y : Fin v) := T.pinnedSlotDensity t scale protect y z
  let d (y : Fin v) := TipPlan.density T.colors (y,z)
  let base (h : A.HostHub) (y : Fin v) := rosterBase O.profile h.val y
  let price (h : A.HostHub) (y : Fin v) := targetCredit O.mask (rosterBase O.profile) h.val y
  let k (h : A.HostHub) := M*(v:Rat)⁻¹*(h.val.pins:Rat)
  let k₀ := b*(v:Rat)+loop+(reject:Rat)
  have iv : 0≤(v:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr J.v0))
  have k0 (h : A.HostHub) : 0≤k h :=
    Rat.mul_nonneg (Rat.mul_nonneg M0 iv) Rat.natCast_nonneg
  have baseBox (h : A.HostHub) (y : Fin v) : Box (base h y) (k h) := by
    exact ((profileBox h.val.site y).mul ⟨by grind,Rat.le_refl⟩).mul
      ⟨by have a := Rat.natCast_nonneg (a:=h.val.pins); grind,Rat.le_refl⟩
  have maskBox (h : A.HostHub) (y : Fin v) :
      Box (base h y-price h y) (if !(O.mask h.val y) then k h else 0) := by
    by_cases hit : O.mask h.val y=true
    · have ne : h.val.site≠y := by intro eq; subst y; rw [self _ h.property] at hit; contradiction
      simp only [price,targetCredit,hit,Bool.not_true,Bool.false_eq_true,ite_false,and_true]
      exact ⟨by grind,by grind⟩
    · have miss : O.mask h.val y=false := Bool.eq_false_iff.mpr hit
      simp only [miss,Bool.not_false,ite_true,price,targetCredit,and_false,Bool.false_eq_true,ite_false]
      have q := baseBox h y
      exact ⟨by have p := q.1; grind,by have p := q.2; grind⟩
  have biasBox (y : Fin v) : Box (d y-c y) (b+(if y=z then loop else 0)) := by
    by_cases hit : y=z
    · subst y
      have dp : c z=0 := dite_eq_right (fun m=>m rfl)
      rw [dp,ite_eq_left rfl]
      exact ⟨by have p := diag.1; grind,by have p := diag.2; grind⟩
    · rw [ite_eq_right hit,Rat.add_zero]
      exact bias y hit
  have row (h : A.HostHub) (y : Fin v) (_ : y∈List.finRange v) :
      Box (f h y*d y*base h y-f h y*c y*price h y)
        (k h*(b+(if y=z then loop else 0)+(if !(O.mask h.val y) then 1 else 0))) := by
    have b := ((T.slot_pin_average_unit a i z a0 a1 h y).mul (biasBox y)).mul (baseBox h y)
    have s := ((T.slot_pin_average_unit a i z a0 a1 h y).mul (color y)).mul (maskBox h y)
    rw [Rat.one_mul] at b
    simp only [Rat.one_mul] at s
    have ex : (if !(O.mask h.val y) then k h else 0)=k h*(if !(O.mask h.val y) then 1 else 0) := by
      cases O.mask h.val y <;> simp
    rw [ex] at s
    have b' := b.add s
    exact ⟨by have p := b'.1; grind,by have p := b'.2; grind⟩
  have hub (h : A.HostHub) (_ : h∈slotPinHubs A i) :
      Box (((List.finRange v).map fun y=>f h y*d y*base h y).sum-
        ((List.finRange v).map fun y=>f h y*c y*price h y).sum) (k h*k₀) := by
    have H := sum_box (List.finRange v) _ _ (row h)
    rw [rat_sum_map_sub,rat_sum_map_scale,rat_sum_map_add,rat_sum_map_add,rat_sum_const,List.length_finRange] at H
    have one : ((List.finRange v).map (fun y=>if y=z then loop else 0)).sum=loop :=
      (Lens.one_site _ (List.nodup_finRange _) (List.mem_finRange z) (fun _=>loop))
    have cnt : ((List.finRange v).map fun y=>if !(O.mask h.val y) then (1:Rat) else 0).sum=
        (anchorReject (O.mask h.val):Rat) := by
      rw [←sum_filter_as_ite,rat_sum_const,Rat.mul_one]; rfl
    rw [one,cnt] at H
    apply H.weaken
    apply Rat.mul_le_mul_of_nonneg_left _ (k0 h)
    have e := Rat.natCast_le_natCast.mpr (deny h.val h.property)
    unfold k₀
    grind
  have U := sum_box (slotPinHubs A i) _ _ hub
  rw [rat_sum_map_sub] at U
  apply U.weaken
  have eq : ((slotPinHubs A i).map fun h=>k h*k₀).sum=
      (M*(v:Rat)⁻¹*k₀)*(guestPinLoad A.hub i:Rat) := by
    rw [←Tape.slot_pin_hubs_load (A:=A) i,←rat_sum_map_scale]
    apply congrArg List.sum
    apply List.map_congr_left
    intro h _
    unfold k
    grind
  rw [eq]
  have geom := A.seat_count J.sound J.same i
  have size := J.size i
  have ord := J.order
  have pin : guestPinLoad A.hub i≤v := by omega
  have K0 : 0≤k₀ := by
    have p := Rat.mul_nonneg b0 (Rat.natCast_nonneg (a:=v))
    have l := Rat.natCast_nonneg (a:=reject)
    unfold k₀
    grind
  have e := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr pin)
    (Rat.mul_nonneg (Rat.mul_nonneg M0 iv) K0)
  have cancel := Rat.inv_mul_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr J.v0))
  have ee : (M*(v:Rat)⁻¹*k₀)*(v:Rat)=M*k₀ := by
    calc
      _ = (M*k₀)*((v:Rat)⁻¹*(v:Rat)) := by grind
      _ = _ := by rw [cancel,Rat.mul_one]
  rwa [ee] at e

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
