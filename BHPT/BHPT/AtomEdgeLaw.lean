module
public import BHPT.TerminalIToPacking

@[expose] public section

namespace BHPT.AtomPrep

open Binary Coins Nibble TerminalMoments
variable {v : Nat}

/-- A genuinely normalized two-marginal edge density, before any
dependent placement. The same object is used for free-pin groups and
for ordinary anchors. -/
structure EdgeLaw (v : Nat) where
  first : Fin v→Rat
  second : Fin v→Rat
  joint : Directed v→Rat
  first_pos : ∀ x,0<first x
  second_pos : ∀ x,0<second x
  joint_nonneg : ∀ e,0≤joint e
  row_sum : ∀ x,((List.finRange v).map (fun y => joint (x,y))).sum=(v:Rat)*first x
  col_sum : ∀ y,((List.finRange v).map (fun x => joint (x,y))).sum=(v:Rat)*second y
  first_sum : ((List.finRange v).map first).sum=(v:Rat)
  second_sum : ((List.finRange v).map second).sum=(v:Rat)

def EdgeLaw.swap (J : EdgeLaw v) : EdgeLaw v where
  first := J.second
  second := J.first
  joint := fun e => J.joint e.swap
  first_pos := J.second_pos
  second_pos := J.first_pos
  joint_nonneg := fun e => J.joint_nonneg e.swap
  row_sum := J.col_sum
  col_sum := J.row_sum
  first_sum := J.second_sum
  second_sum := J.first_sum

def EdgeLaw.orient (J : EdgeLaw v) (sense : Bool) : EdgeLaw v := if sense then J else J.swap

def EdgeLaw.forward (J : EdgeLaw v) (x y : Fin v) : Rat := J.joint (x,y)/((v:Rat)*J.first x)

def EdgeLaw.onHost (J : EdgeLaw v) (x : Fin v) : Rat := J.first x/(v:Rat)

theorem edge_law_swap_back (J : EdgeLaw v) : J.swap.swap=J := by
  cases J
  rfl

theorem forward_nonneg (J : EdgeLaw v) (x y : Fin v) : 0≤J.forward x y := by
  exact Rat.mul_nonneg (J.joint_nonneg _) (Rat.le_of_lt (Rat.inv_pos.mpr
    (Rat.mul_pos (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt x.isLt)) (J.first_pos x))))

theorem forward_normalized (J : EdgeLaw v) (x : Fin v) :
    ((List.finRange v).map (J.forward x)).sum=1 := by
  have p := Rat.mul_pos (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt x.isLt)) (J.first_pos x)
  have e : J.forward x=(fun y => (((v:Rat)*J.first x)⁻¹)*J.joint (x,y)) := by
    funext y
    exact Rat.mul_comm ..
  rw [e,rat_sum_map_scale,J.row_sum]
  exact Rat.inv_mul_cancel _ (Rat.ne_of_gt p)

theorem marginal_normalized (J : EdgeLaw v) (v0 : 0<v) :
    ((List.finRange v).map J.onHost).sum=1 := by
  have e : J.onHost=(fun x => ((v:Rat)⁻¹)*J.first x) := by
    funext x
    exact Rat.mul_comm ..
  rw [e,rat_sum_map_scale,J.first_sum]
  exact Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))

theorem forward_pair_probability (J : EdgeLaw v) (x y : Fin v) :
    J.onHost x*J.forward x y=J.joint (x,y)/((v:Rat)*(v:Rat)) := by
  have p := Rat.mul_inv_cancel (J.first x) (Rat.ne_of_gt (J.first_pos x))
  unfold EdgeLaw.onHost EdgeLaw.forward
  simp only [Rat.div_def,Rat.inv_mul_rev]
  grind

theorem forward_child_probability (J : EdgeLaw v) (y : Fin v) :
    ((List.finRange v).map (fun x => J.onHost x*J.forward x y)).sum=J.swap.onHost y := by
  have f : (fun x => J.onHost x*J.forward x y)=fun x => (((v:Rat)*(v:Rat))⁻¹)*J.joint (x,y) := by
    funext x
    rw [forward_pair_probability]
    exact Rat.mul_comm ..
  rw [f,rat_sum_map_scale,J.col_sum]
  have n := Rat.inv_mul_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt)))
  unfold EdgeLaw.onHost EdgeLaw.swap
  simp only [Rat.div_def,Rat.inv_mul_rev]
  grind

theorem orient_pair_symm (J : EdgeLaw v) (sense : Bool) (y z : Fin v) :
    (J.orient sense).joint (y,z)+(J.orient sense).joint (z,y)=
      J.joint (y,z)+J.joint (z,y) := by
  cases sense
  · exact Rat.add_comm ..
  · rfl

theorem transition_cap (J : EdgeLaw v) (M : Rat) (_M0 : 0≤M) (x y : Fin v)
    (h : J.joint (x,y)≤M*J.first x) :
    J.forward x y≤M/(v:Rat) := by
  let f := J.first x
  let p := (v:Rat)
  have posp : 0<p := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt x.isLt)
  have posf : 0<f := J.first_pos x
  have d := Rat.mul_pos posp posf
  have e := Rat.div_mul_cancel (a := M) (Rat.ne_of_gt posp)
  have cap : (M/p)*(p*f)=M*f := by rw [←Rat.mul_assoc,e]
  apply Rat.le_of_mul_le_mul_right _ d
  change J.joint (x,y)/(p*f)*(p*f)≤_
  rw [Rat.div_mul_cancel (Rat.ne_of_gt d),cap]
  exact h

end BHPT.AtomPrep
