module
public import BHPT.SolMarkedPinGuarded
public import BHPT.TerminalPinLowerForecast

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Binary Coins Nibble PinMerge PinSample TerminalMoments PinColor
variable {g v K n c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} (J : TipBook R A n)
    {P : BulkPaint v g c} (O : BulkHubOffer P A.hub)

theorem pin_guarded_loss (old : List (Edge v)) (sk : Fin g→List (Fin v))
    (Z : List (Fin v)) (r D₀ : Nat) (degree : ∀ x,(rosterIncidence A.hub x).length≤D₀)
    (mask : O.mask=actualPinMask A.hub old sk Z r)
    (profile : O.profile=J.book.pin.O) (p M : Rat) (p0 : 0≤p) (p1 : p≤1) (M0 : 0≤M)
    (face : ∀ x y,Box (O.profile x y) M) (pinCap : ∀ h∈A.hub,h.pins≤v) (y z : Fin v) :
    Box (J.pinGoal (jMean D p y)-J.guardedMarkPin O y z p)
      (BulkHubOffer.incomingGuardFee old sk Z r D₀ M y) := by
  let W := J.pinMarkWeight (fun _=>false) z
  let b := fun h : HubPlacement v g => p*(W.rowMass h*(h.pins:Rat)⁻¹)
  let b₀ := rosterBase (g:=g) O.profile
  let sel := fun h : HubPlacement v g => !(O.mask h y)
  have exactMean : J.pinGoal (jMean D p y)=(A.hub.map fun h=>b h*b₀ h y).sum := by
    rw [J.pin_mark_goal p y]
    conv => rhs; rw [←List.attach_map_val]
    apply congrArg List.sum
    apply List.map_congr_left
    intro h _
    have act := Rat.natCast_pos.mpr (O.active h.val h.property)
    have inv := Rat.inv_mul_cancel (h.val.pins:Rat) (Rat.ne_of_gt act)
    have e := W.row_mass h
    dsimp only [b,b₀,Function.comp_def,rosterBase]
    rw [e,profile]
    simp only [Rat.div_def]
    have sameR : W h=J.pinMarkWeight (fun _=>false) y h := rfl
    rw [sameR]
    grind
  have baseBound h (hm : h∈A.hub) : Box (b₀ h y) M := by
    have v0 := Rat.natCast_pos.mpr O.order
    have m0 : 0≤(v:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr v0)
    have up := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (pinCap h hm)) m0
    rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt v0)] at up
    have b : Box ((h.pins:Rat)*(v:Rat)⁻¹) 1 := ⟨by
      exact Rat.le_trans (by decide) (Rat.mul_nonneg Rat.natCast_nonneg m0),up⟩
    have k := (face h.site y).mul b
    rw [Rat.mul_one] at k
    have eq : O.profile h.site y*((h.pins:Rat)*(v:Rat)⁻¹)=b₀ h y := by
      simp only [b₀,rosterBase]
      grind
    rwa [eq] at k
  have row h (hm : h∈A.hub) :
      Box (b h*b₀ h y-b h*targetCredit O.mask b₀ h y) (if sel h then M else 0) := by
    by_cases e : O.mask h y=true
    · have no : h.site≠y := by
        intro eq
        rw [mask] at e
        exact (of_decide_eq_true e) (List.mem_cons.mpr (.inl eq.symm))
      simp only [targetCredit,e,and_true,sel,Bool.not_true,Bool.false_eq_true,ite_false]
      exact ⟨by grind,by grind⟩
    · have f : O.mask h y=false := by cases k : O.mask h y <;> simp_all
      simp only [targetCredit,f,Bool.false_eq_true,and_false,ite_false,sel,Bool.not_false,ite_true,
        Rat.mul_zero]
      have ratio : Box (W.rowMass h*(h.pins:Rat)⁻¹) 1 :=
        (J.markedPinPrice O (fun _=>false) z).small h hm
      have a := (show Box p 1 from ⟨Rat.le_trans (by decide) p0,p1⟩).mul ratio
      simp only [Rat.mul_one] at a
      have q := a.mul (baseBound h hm)
      have e : b h*b₀ h y-0=b h*b₀ h y := by grind
      rw [e]
      simpa only [b,Rat.one_mul] using q
  have E := sum_box A.hub _ _ row
  rw [rat_sum_map_sub,←sum_filter_as_ite,rat_sum_const] at E
  rw [exactMean]
  have size := Rat.natCast_le_natCast.mpr (PinColumnGuard.omitted_size A.hub old sk Z r D₀ degree y O.unique)
  rw [←mask] at size
  unfold guardedMarkPin BulkHubOffer.incomingGuardFee
  rw [Rat.mul_comm M _]
  exact E.weaken (Rat.mul_le_mul_of_nonneg_right size M0)

end BHPT.AtomPrep.AtomDecomposition.TipBook
