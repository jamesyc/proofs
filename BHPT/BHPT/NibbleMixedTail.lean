module
public import BHPT.MixedTestWidth
public import BHPT.TailScale
public import BHPT.CoinChoose

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

theorem width_negative {α : Type} [DecidableEq α] {F : (α→Bool)→Rat} {a : α} {W : Rat}
    (h : HasWidth F a W) : HasWidth (fun b => -F b) a W := by
  intro b
  obtain ⟨x,y⟩ := h b
  constructor <;> grind

theorem late_weighted_cost (S : State G) (U : List (Fin v)) (ω : Address v m→Bool)
    (p : Address v m→Rat) (scale W : Rat) (q0 : 0≤scale) (w0 : 0≤W) (law : ∀ a,0≤p a)
    (B : Nat) (rank : ∀ e,(G.support e).length≤B) (R : Rat) (r0 : 0≤R)
    (rows : ∀ x,((markedPositions S [x]).map fun e => p (.inl e)).sum≤R)
    (zero : ∀ e,(G.support e).all S.active=false → p (.inl e)=0) :
    let d := fun a => if stillRelevant S U ω a then W else 0
    ((secondLayer G U).map fun a => 2*(scale*d a)*(scale*d a)*p a).sum≤
      2*(scale*W)*(scale*W)*((U.length:Rat)*(B:Rat)*R) := by
  dsimp
  have eq :
      ((secondLayer G U).map fun a => 2*(scale*(if stillRelevant S U ω a then W else 0))*
        (scale*(if stillRelevant S U ω a then W else 0))*p a).sum=
       2*(scale*W)*(scale*W)*((secondLayer G U).map fun a => if stillRelevant S U ω a then p a else 0).sum := by
    rw [←rat_sum_map_scale]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    by_cases h : stillRelevant S U ω a=true <;>
      simp [h,Rat.mul_zero,Rat.zero_mul]
  rw [eq]
  have n := Rat.mul_nonneg q0 w0
  exact Rat.mul_le_mul_of_nonneg_left (late_layer_mass S U ω p law B rank R r0 rows zero)
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) n) n)

/-- Actual signed two-stage concentration in the shared raw law. The
second stage pays only marks that can still interfere with a provisional
assignment, not all marks in the complementary exposure. -/
theorem mixed_test_tail (S : State G) (T : ProductTest v m) (U : List (Fin v)) (sign : Bool)
    (und : U.Nodup) (B D : Nat) (b0 : 1≤B) (rank : ∀ e,(G.support e).length≤B)
    (terms : ∀ t∈T,t.length≤B)
    (incidence : ∀ x, count T (fun t => hasSite t x)≤D)
    (contains : ∀ t∈T,∀ f∈t,f.site∈U)
    (C : Rat) (c1 : 1≤C) (box : ∀ t∈T,∀ f∈t,f.Boxed C)
    (p : Address v m→Rat) (law : ∀ a,0≤p a ∧ p a≤1)
    (R : Rat) (r0 : 0≤R) (rows : ∀ x,((markedPositions S [x]).map fun e => p (.inl e)).sum≤R)
    (inactiveZero : ∀ e,(G.support e).all S.active=false → p (.inl e)=0)
    (q₀ q₁ : TailScale)
    (jump₀ : q₀.scale*(mixedWidth B D C)≤1/2)
    (jump₁ : q₁.scale*(mixedWidth B D C)≤1/2)
    (var₀ : 2*(q₀.scale*(mixedWidth B D C))*(q₀.scale*(mixedWidth B D C))*((U.length:Rat)*(R+1))≤1/2)
    (var₁ : 2*(q₁.scale*(mixedWidth B D C))*(q₁.scale*(mixedWidth B D C))*((U.length:Rat)*(B:Rat)*R)≤1/2) :
    expectation p (addresses v m)
      (upperEvent (signed sign (testScore S T)) (expectation p (addresses v m) (signed sign (testScore S T)))
        (q₀.error+q₁.error)) ≤ q₀.loss+q₁.loss := by
  let W := mixedWidth B D C
  let A := firstLayer G U
  let Z := secondLayer G U
  let Eval := signed sign (testScore S T)
  have wp : 0≤W := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide)
    (Rat.pow_nonneg (by grind))) Rat.natCast_nonneg) Rat.natCast_nonneg
  have original := mixed_test_width S T B D b0 rank terms incidence C c1 box
  have w a : HasWidth Eval a W := by
    cases sign
    · exact width_negative (original a)
    · exact original a
  have aND : A.Nodup := (addresses_nodup v m).filter _
  have zND : Z.Nodup := (addresses_nodup v m).filter _
  have early : expectation p A (upperEvent (conditionalMean p A Z Eval)
      (expectation p (addresses v m) Eval) q₀.error)≤q₀.loss := by
    have split := expectation_cond p (addresses v m) (addresses_nodup v m) (seen G U) Eval
    change expectation p (addresses v m) Eval=expectation p A (conditionalMean p A Z Eval) at split
    rw [split]
    apply q₀.bound p A aND (fun a _ => law a) _ (fun _ => W)
      (fun a ha => conditional_width p A Z (fun a _ => law a) Eval ha (w a))
      (fun _ _ => jump₀)
    rw [rat_sum_map_scale]
    have rate := first_layer_mass S U und p law R rows inactiveZero
    have sw0 := Rat.mul_nonneg q₀.scale0 wp
    have nn := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) sw0) sw0
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left rate nn) var₀
  have late ω :
      expectation p Z (upperEvent (fun σ => Eval (overlay A ω σ))
        (conditionalMean p A Z Eval ω) q₁.error)≤q₁.loss := by
    let d a := if stillRelevant S U ω a then W else 0
    apply q₁.bound p Z zND (fun a _ => law a) _ d
    · intro a ha
      have width := late_width S U T W contains original ω ha
      cases sign
      · exact width_negative width
      · exact width
    · intro a _
      dsimp [d]
      split
      · exact jump₁
      · rw [Rat.mul_zero]
        grind
    · have h := late_weighted_cost S U ω p q₁.scale W q₁.scale0 wp (fun a => (law a).1) B rank R r0 rows inactiveZero
      exact Rat.le_trans h var₁
  exact two_stage_tail p (addresses v m) (addresses_nodup v m) (fun a _ => law a)
    (seen G U) Eval q₀.error q₁.error q₀.loss q₁.loss early late

end BHPT.Nibble
