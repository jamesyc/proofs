module
public import BHPT.TerminalDegreeCompose

@[expose] public section
namespace BHPT.TerminalMoments.TerminalDegreeProbe
open Binary Coins Nibble AtomPrep AtomPrep.PinMerge AtomPrep.PinColor
variable {v g : Nat}

def menu (g : Nat) (v0 : 0<v) : List (BulkColumn v g 5) :=
  (List.finRange v).map fun y => column y 1 v0

theorem printed_cost (v0 : 0<v) (P : BulkPaint v g 5) (y : Fin v) :
    (column y 1 v0).cost P ≤ 1 := by
  let k := (v:Rat)⁻¹
  have pos : 0 ≤ k := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  have h (z : Fin v) (_ : z∈List.finRange v) :
      (coefficient y z).abs * ((wires (g:=g) y (1:Fin 5) z).length:Rat) *
       ((wires y 1 z).map (BulkWire.allow P)).prod ≤ k := by
    by_cases eq : y=z
    · rw [wires,dite_eq_right (not_not_intro eq)]
      change _*0*1≤k
      rw [Rat.mul_zero,Rat.zero_mul]
      exact pos
    · simp only [wires,dite_eq_left eq,List.length_cons,List.length_nil,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,BulkWire.allow,Rat.mul_one,coefficient,ite_eq_right eq]
      change k.abs * 1 ≤ k
      rw [Rat.abs_of_nonneg pos,Rat.mul_one]
      exact Rat.le_refl
  have H := rat_sum_map_le _ _ (fun _=>k) h
  rw [rat_sum_const,List.length_finRange] at H
  have e : (v:Rat)*k=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  rw [e] at H
  exact H

def fee (C : SColorScale) (v : Nat) (δ e : Rat) : Rat :=
  (3*δ + e + 2*C.ε*C.stock⁻¹)*(v:Rat)+1

theorem read_menu {B : NativeBank v g} {C : SColorScale} (v0 : 0<v)
    (T : SColorTargets B C) (n : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (sym : ∀ x z,T.ideal x z=T.ideal z x)
    (d : Nat) (keep : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize (T.bulkPaint n scale protect) keep)→Bool) (σ : BulkTape v g 5)
    (δ e : Rat) (e0 : 0≤e)
    (obs : let P := T.bulkPaint n scale protect
      ∀ Y∈menu g v0,Box (scoreOf (Y.late P d keep ω) σ-Y.Estimate P) (3*δ+Y.cost P*e)) :
    let P := T.bulkPaint n scale protect
    let st : BulkStatus v g := fun p=>P.bank.portState P.rounds d keep p ω
    ∀ y,C.leaf*anchorSum (T.ideal y)-fee C v δ e≤((rawTerminalGraph P st σ 1).degree y:Rat) := by
  intro P st y
  have m : column y 1 v0 ∈ menu g v0 :=
    List.mem_map.mpr ⟨y,List.mem_finRange y,rfl⟩
  have h := obs _ m
  have c := Rat.mul_le_mul_of_nonneg_right (printed_cost v0 P y) e0
  rw [Rat.one_mul] at c
  have bound := from_sample y v0 T n scale protect sym d keep ω σ (3*δ+e)
    (h.weaken (Rat.add_le_add_left.mpr c))
  have low := bound.1
  change -(fee C v δ e) ≤ ((rawTerminalGraph P st σ 1).degree y:Rat)-C.leaf*anchorSum (T.ideal y) at low
  grind
end BHPT.TerminalMoments.TerminalDegreeProbe
