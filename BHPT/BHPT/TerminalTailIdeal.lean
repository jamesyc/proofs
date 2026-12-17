module
public import BHPT.TerminalPhysicalDelta
public import BHPT.AtomStockChooseS

@[expose] public section

namespace BHPT.TerminalMoments
open Binary Coins Nibble AtomPrep.PinMerge AtomPrep.PinColor
variable {v g : Nat} {B : NativeBank v g} {C : SColorScale}

namespace TailProbe

variable (X : TailProbe v g 5) (T : SColorTargets B C)

def physicalAim (y z : Fin v) : Rat := C.leaf*T.ideal y z

def seatAim (i : Fin g) (z : Fin v) : Rat := T.terminal i z+C.κ/20

theorem physical_aim_unit (y z : Fin v) : Box (physicalAim T y z) 1 := by
  have sp := SColorTargets.stock_pos (C:=C)
  have rp := T.remainderRoom y z
  have il : 0≤T.ideal y z := Rat.le_trans (Rat.le_of_lt C.δ0) (T.ideal_floor y z)
  have lp : 0≤C.leaf := by have a := C.term0; have b := C.ε0; grind
  have eq : C.stock*T.ideal y z=T.remainder y z := by
    unfold SColorTargets.ideal
    rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt sp)]
  have a := Rat.mul_nonneg lp il
  have b := Rat.mul_le_mul_of_nonneg_right C.leaf_le il
  rw [eq] at b
  exact ⟨Rat.le_trans (by decide : -(1:Rat)≤0) a,Rat.le_trans b rp.2⟩

theorem seat_aim_unit (i : Fin g) (z : Fin v) : Box (seatAim T i z) 1 := by
  have a := T.terminal_nonneg i z
  have p := T.pin_nonneg i z
  have q := T.ordinary_nonneg i z
  have b := T.combined i z
  have k := C.κ0
  have rat : (0:Rat)<(20:Rat)⁻¹ ∧ (20:Rat)⁻¹≤(2:Rat)⁻¹ := by decide +kernel
  have e := Rat.mul_le_mul_of_nonneg_left rat.2 (Rat.le_of_lt k)
  have n := Rat.mul_nonneg (Rat.le_of_lt k) (Rat.le_of_lt rat.1)
  unfold seatAim
  simp only [Rat.div_def] at b ⊢
  exact ⟨by grind,by grind⟩

theorem ideal_le_stock_inverse (y z : Fin v) : T.ideal y z ≤ C.stock⁻¹ := by
  unfold SColorTargets.ideal
  rw [Rat.div_def]
  have a := Rat.mul_le_mul_of_nonneg_right (T.remainderRoom y z).2
    (Rat.le_of_lt (Rat.inv_pos.mpr (SColorTargets.stock_pos (C:=C))))
  rwa [Rat.one_mul] at a

private theorem singleton_count (y : Fin v) :
    ((List.finRange v).filter (fun z => decide (y=z))).length=1 := by
  have n := (List.nodup_finRange v).filter (fun z => decide (y=z))
  have p : ((List.finRange v).filter (fun z => decide (y=z))).Perm [y] := by
    apply (List.perm_ext_iff_of_nodup n (by simp)).mpr
    intro z
    simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,List.mem_singleton]
    exact Eq.comm
  exact p.length_eq

/-- The physical paint uses \(\lambda-2\varepsilon\), not \(\lambda\).
The correction uses the real reserve denominator, counts a diagonal
once, and costs nothing for the slot density, which is exact. -/
theorem exact_S_forecast (v0 : 0<v) (n : Nat)
    (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (ink : X.ink=1) (sym : ∀ x y,T.ideal x y=T.ideal y x) :
    Box ((X.column v0).Estimate (T.bulkPaint n scale protect)-
      (v:Rat)⁻¹*X.model (physicalAim T X.host) (seatAim T X.guest))
      (2*C.ε*C.stock⁻¹+(v:Rat)⁻¹) := by
  classical
  let y := X.host
  let i := X.guest
  let w := X.weight
  let E : Fin v→Rat := fun z=>(C.leaf-2*C.ε)*T.ideal y z
  let S := seatAim T i
  have te := X.expected v0 (T.bulkPaint n scale protect)
  have eq : (X.column v0).Estimate (T.bulkPaint n scale protect)=
      (v:Rat)⁻¹*((List.finRange v).map (fun z=>if y=z then 0 else w z*E z*S z)).sum := by
    rw [te]
    apply congrArg ((v:Rat)⁻¹*·)
    apply congrArg List.sum
    apply List.map_congr_left
    intro z _
    change Fin v at z
    by_cases ez : y=z
    · have a : X.host=z := ez
      simp only [ez,a,ite_true]
    · have ez' : X.host≠z := ez
      simp only [dite_eq_left ez',ite_eq_right ez',ite_eq_right ez]
      rw [ink,T.exact_color_density,T.exact_color_density,T.physical_colors,T.slot_colors]
      change w z*((C.leaf-2*C.ε)*T.ideal (Edge.ofDistinct y z ez).low (Edge.ofDistinct y z ez).high)*S z=_
      have orientation : T.ideal (Edge.ofDistinct y z ez).low (Edge.ofDistinct y z ez).high=T.ideal y z := by
        unfold Edge.ofDistinct
        split
        · rfl
        · exact sym _ _
      rw [orientation]
  rw [eq]
  let L := List.finRange v
  let d := 2*C.ε*C.stock⁻¹
  have δ : 0≤d := Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt C.ε0))
    (Rat.le_of_lt (Rat.inv_pos.mpr (SColorTargets.stock_pos (C:=C))))
  have obs_eq : X.model (physicalAim T X.host) (seatAim T X.guest)=
      (L.map (fun z=>physicalAim T y z*S z*w z)).sum := rfl
  rw [obs_eq]
  have fac (a b : Rat) : (v:Rat)⁻¹*a-(v:Rat)⁻¹*b=(v:Rat)⁻¹*(a-b) := by grind
  rw [fac,←rat_sum_map_sub]
  have term (z : Fin v) (_ : z∈L) :
      Box ((if y=z then 0 else w z*E z*S z)-(physicalAim T y z*S z*w z))
        (d+(if y=z then 1 else 0)) := by
    by_cases h : y=z
    · rw [ite_eq_left h,ite_eq_left h]
      have b := ((physical_aim_unit T y z).mul (seat_aim_unit T i z)).mul (X.bound z)
      simp only [Rat.one_mul] at b
      exact (show Box (0-(physicalAim T y z*S z*w z)) 1 from
        ⟨by have a:=b.1; have c:=b.2; grind,by have a:=b.1; have c:=b.2; grind⟩).weaken (by grind)
    · rw [ite_eq_right h,ite_eq_right h,Rat.add_zero]
      have b : Box (2*C.ε*T.ideal y z) d := by
        have m := Rat.mul_le_mul_of_nonneg_left (ideal_le_stock_inverse T y z)
          (Rat.mul_nonneg (by decide : (0:Rat)≤2) (Rat.le_of_lt C.ε0))
        have p := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) (Rat.le_of_lt C.ε0))
          (Rat.le_trans (Rat.le_of_lt C.δ0) (T.ideal_floor y z))
        exact ⟨by grind,m⟩
      have a := ((X.bound z).mul b).mul (seat_aim_unit T i z)
      simp only [Rat.one_mul,Rat.mul_one] at a
      have e : w z*E z*S z-physicalAim T y z*S z*w z=
          0-(w z*(2*C.ε*T.ideal y z)*S z) := by
        unfold E physicalAim
        grind
      rw [e]
      exact ⟨by have p:=a.1; have q:=a.2; grind,by have p:=a.1; have q:=a.2; grind⟩
  have pay := sum_box L _ _ term
  have diag : (L.map (fun z=>if y=z then (1:Rat) else 0)).sum=1 := by
    have rel : (L.map (fun z=>if y=z then (1:Rat) else 0))=
        (L.map (fun z=>if decide (y=z) then (1:Rat) else 0)) := by
      apply List.map_congr_left
      intro z _
      simp only [decide_eq_true_eq]
    rw [rel,←sum_filter_as_ite,rat_sum_const,Rat.mul_one]
    change (((List.finRange v).filter (fun z => decide (y=z))).length:Rat)=1
    rw [singleton_count]
    decide +kernel
  rw [rat_sum_map_add,rat_sum_const,List.length_finRange,diag] at pay
  have inv0 := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  have mul := (show Box (v:Rat)⁻¹ (v:Rat)⁻¹ from ⟨by grind,Rat.le_refl⟩).mul pay
  have inv := Rat.inv_mul_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  have e : (v:Rat)⁻¹*((v:Rat)*d+1)=d+(v:Rat)⁻¹ := by grind
  rwa [e] at mul

end TailProbe
end BHPT.TerminalMoments
