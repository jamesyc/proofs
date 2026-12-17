module
public import BHPT.TerminalRawDegree

@[expose] public section

namespace BHPT.TerminalMoments.TerminalDegreeProbe
open Binary Coins Nibble AtomPrep AtomPrep.PinMerge AtomPrep.PinColor
variable {v g : Nat} {B : NativeBank v g} {C : SColorScale}

theorem from_sample (y : Fin v) (v0 : 0<v) (T : SColorTargets B C)
    (n : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (sym : ∀ x z,T.ideal x z=T.ideal z x)
    (d : Nat) (keep : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize (T.bulkPaint n scale protect) keep)→Bool) (σ : BulkTape v g 5)
    (η : Rat)
    (obs : let P := T.bulkPaint n scale protect
      let Y := column (g:=g) y (1:Fin 5) v0
      Box (scoreOf (Y.late P d keep ω) σ-Y.Estimate P) η) :
    let P := T.bulkPaint n scale protect
    let st : BulkStatus v g := fun p=>P.bank.portState P.rounds d keep p ω
    Box (((rawTerminalGraph P st σ 1).degree y:Rat)-C.leaf*anchorSum (T.ideal y))
      ((η+2*C.ε*C.stock⁻¹)*(v:Rat)+1) := by
  intro P st
  let G := rawTerminalGraph P st σ 1
  let μ := C.leaf-2*C.ε
  let p := column (g:=g) y (1:Fin 5) v0
  have R := realized y (1:Fin 5) v0 P d keep ω σ
  have E := forecast y v0 T n scale protect sym
  change Box (scoreOf (p.late P d keep ω) σ-p.Estimate P) η at obs
  change scoreOf (p.late P d keep ω) σ=(v:Rat)⁻¹*(G.degree y:Rat) at R
  change p.Estimate P=(v:Rat)⁻¹*(μ*anchorSum (T.ideal y)-μ*T.ideal y y) at E
  rw [R,E] at obs
  have n0 : 0≤(v:Rat) := Rat.natCast_nonneg
  have a := obs.mul (show Box (v:Rat) (v:Rat) from ⟨by grind,Rat.le_refl⟩)
  have inv := Rat.inv_mul_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  have simpl (x m : Rat) : ((v:Rat)⁻¹*x-(v:Rat)⁻¹*m)*(v:Rat)=x-m := by grind
  rw [simpl] at a
  have a₁ := sum_nonneg (List.finRange v) (T.ideal y)
    (fun z _ => Rat.le_trans (Rat.le_of_lt C.δ0) (T.ideal_floor y z))
  change 0≤anchorSum (T.ideal y) at a₁
  have a₂ := rat_sum_map_le (List.finRange v) (T.ideal y) (fun _ => C.stock⁻¹)
    (fun z _ => TailProbe.ideal_le_stock_inverse T y z)
  rw [rat_sum_const,List.length_finRange] at a₂
  change anchorSum (T.ideal y)≤(v:Rat)*C.stock⁻¹ at a₂
  have μ0 : 0≤μ := Rat.le_of_lt C.term0
  have y0 := Rat.le_trans (Rat.le_of_lt C.δ0) (T.ideal_floor y y)
  have dy0 := Rat.mul_nonneg μ0 y0
  have dy1 : μ*T.ideal y y≤1 := Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right (by have c := C.ε0; unfold μ; grind) y0)
    (TailProbe.physical_aim_unit T y y).2
  have ep := Rat.mul_nonneg (by decide : (0:Rat)≤2) (Rat.le_of_lt C.ε0)
  have l := Rat.mul_nonneg ep a₁
  have u := Rat.mul_le_mul_of_nonneg_left a₂ ep
  have f : Box (μ*anchorSum (T.ideal y)-μ*T.ideal y y-C.leaf*anchorSum (T.ideal y))
      ((2*C.ε*C.stock⁻¹)*(v:Rat)+1) := by
    have bill : μ*anchorSum (T.ideal y)-μ*T.ideal y y-C.leaf*anchorSum (T.ideal y)=
        -(2*C.ε*anchorSum (T.ideal y))-μ*T.ideal y y := by
      unfold μ
      grind
    rw [bill]
    have G : 2*C.ε*anchorSum (T.ideal y)+μ*T.ideal y y≤(2*C.ε*C.stock⁻¹)*(v:Rat)+1 := by
      have b := rat_add_le u dy1
      grind
    have p : 0≤(2*C.ε*C.stock⁻¹)*(v:Rat)+1 := by
      have a := Rat.mul_nonneg (Rat.mul_nonneg ep (Rat.le_of_lt (Rat.inv_pos.mpr
        (SColorTargets.stock_pos (C:=C))))) n0
      grind
    exact ⟨by grind,by grind⟩
  have h := a.add f
  have eq : ((G.degree y:Rat)-(μ*anchorSum (T.ideal y)-μ*T.ideal y y)) +
      (μ*anchorSum (T.ideal y)-μ*T.ideal y y-C.leaf*anchorSum (T.ideal y))=
      (G.degree y:Rat)-C.leaf*anchorSum (T.ideal y) := by grind
  rw [eq] at h
  exact h.weaken (by grind)
end BHPT.TerminalMoments.TerminalDegreeProbe
