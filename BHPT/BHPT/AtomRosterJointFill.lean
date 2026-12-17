module
public import BHPT.AtomRosterJointRaw

@[expose] public section

/-! A true conditional Markov law at exceptional hubs is built
from the same raw table. Missing-coordinate entries are filled
before one global exact normalization; no claim is made that
deleting such coordinates preserves either exact marginal. -/
namespace BHPT.AtomPrep

open Coins Nibble
variable {v : Nat}

def SignedJointLaw.fill (Q : SignedJointLaw v) (good : Fin v→Bool) (x y : Fin v) : Rat :=
  if good x && good y then Q.joint (x,y) else 1

def SignedJointLaw.fillRow (Q : SignedJointLaw v) (good : Fin v→Bool) (x : Fin v) :=
  anchorSum (Q.fill good x)/(v:Rat)

def SignedJointLaw.fillCol (Q : SignedJointLaw v) (good : Fin v→Bool) (y : Fin v) :=
  anchorSum (fun x => Q.fill good x y)/(v:Rat)

def SignedJointLaw.fillMean (Q : SignedJointLaw v) (good : Fin v→Bool) :=
  anchorSum (Q.fillRow good)/(v:Rat)

theorem SignedJointLaw.fill_mean_col (Q : SignedJointLaw v) (good : Fin v→Bool) :
    anchorSum (Q.fillCol good)/(v:Rat)=Q.fillMean good := by
  unfold SignedJointLaw.fillMean SignedJointLaw.fillCol SignedJointLaw.fillRow anchorSum
  simp only [Rat.div_def,Rat.mul_comm _ ((v:Rat)⁻¹),rat_sum_map_scale]
  rw [rat_sum_map_swap]

theorem SignedJointLaw.filled_bounds (Q : SignedJointLaw v) (good : Fin v→Bool)
    (d M : Rat) (d1 : d≤1) (M1 : 1≤M)
    (raw : ∀ x y,good x=true→good y=true→d≤Q.joint (x,y) ∧ Q.joint (x,y)≤M) :
    ∀ x y,d≤Q.fill good x y ∧ Q.fill good x y≤M := by
  intro x y
  unfold SignedJointLaw.fill
  split
  · rename_i h
    have t := Bool.and_eq_true_iff.mp h
    exact raw x y t.1 t.2
  · exact ⟨d1,M1⟩

private theorem density_mean_box (f : Fin v→Rat) (v0 : 0<v) (d M : Rat) (b : ∀ y,d≤f y ∧ f y≤M) :
    d≤anchorSum f/(v:Rat) ∧ anchorSum f/(v:Rat)≤M := by
  have n := Rat.natCast_pos.mpr v0
  have i := Rat.le_of_lt (Rat.inv_pos.mpr n)
  have iv := Rat.mul_inv_cancel _ (Rat.ne_of_gt n)
  have l := rat_sum_map_le (List.finRange v) (fun _ => d) f (fun y _ => (b y).1)
  have u := rat_sum_map_le (List.finRange v) f (fun _ => M) (fun y _ => (b y).2)
  rw [rat_sum_const,List.length_finRange,←anchorSum] at l u
  have l' := Rat.mul_le_mul_of_nonneg_right l i
  have u' := Rat.mul_le_mul_of_nonneg_right u i
  simp only [Rat.div_def]
  exact ⟨by grind,by grind⟩

theorem SignedJointLaw.fill_marginal_bounds (Q : SignedJointLaw v) (good : Fin v→Bool)
    (v0 : 0<v) (d M : Rat) (b : ∀ x y,d≤Q.fill good x y ∧ Q.fill good x y≤M) :
    (∀ x,d≤Q.fillRow good x ∧ Q.fillRow good x≤M) ∧
      (∀ y,d≤Q.fillCol good y ∧ Q.fillCol good y≤M) ∧
      (d≤Q.fillMean good ∧ Q.fillMean good≤M) := by
  have r x := density_mean_box (Q.fill good x) v0 d M (b x)
  exact ⟨r,fun y => density_mean_box (fun x => Q.fill good x y) v0 d M (fun x => b x y),
    density_mean_box (Q.fillRow good) v0 d M r⟩

/-- Exact joint row and column stochasticity on the full host,
including the arbitrary replacements at unusable names. -/
def SignedJointLaw.filledLaw (Q : SignedJointLaw v) (good : Fin v→Bool) (v0 : 0<v)
    (d M : Rat) (d0 : 0<d) (b : ∀ x y,d≤Q.fill good x y ∧ Q.fill good x y≤M) : EdgeLaw v := by
  let T := Q.fillMean good
  have m := Q.fill_marginal_bounds good v0 d M b
  have n := Rat.natCast_pos.mpr v0
  have T0 : 0<T := by have z := m.2.2.1; change d≤T at z; grind
  have Tinv := Rat.inv_pos.mpr T0
  have Vi := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt n)
  have Ti := Rat.inv_mul_cancel T (Rat.ne_of_gt T0)
  have f (x : Fin v) : 0<Q.fillRow good x := by have r := (m.1 x).1; grind
  have c (y : Fin v) : 0<Q.fillCol good y := by have r := (m.2.1 y).1; grind
  refine ⟨fun y => T⁻¹*Q.fillRow good y,fun y => T⁻¹*Q.fillCol good y,fun e => T⁻¹*Q.fill good e.1 e.2,
    fun y => Rat.mul_pos Tinv (f y),fun y => Rat.mul_pos Tinv (c y),
    fun e => Rat.mul_nonneg (Rat.le_of_lt Tinv) (Rat.le_trans (Rat.le_of_lt d0) (b e.1 e.2).1),?_,?_,?_,?_⟩
  · intro x
    rw [rat_sum_map_scale]
    change T⁻¹*anchorSum (Q.fill good x)=(v:Rat)*(T⁻¹*(anchorSum (Q.fill good x)/(v:Rat)))
    simp only [Rat.div_def]
    grind
  · intro y
    rw [rat_sum_map_scale]
    change T⁻¹*anchorSum (fun x => Q.fill good x y)=(v:Rat)*(T⁻¹*(anchorSum (fun x => Q.fill good x y)/(v:Rat)))
    simp only [Rat.div_def]
    grind
  · rw [rat_sum_map_scale]
    change T⁻¹*anchorSum (Q.fillRow good)=(v:Rat)
    change T⁻¹*(anchorSum (Q.fillRow good)/(v:Rat))=1 at Ti
    simp only [Rat.div_def] at Ti
    grind
  · rw [rat_sum_map_scale]
    change T⁻¹*anchorSum (Q.fillCol good)=(v:Rat)
    have same := Q.fill_mean_col good
    change anchorSum (Q.fillCol good)/(v:Rat)=T at same
    have r := congrArg (fun q =>T⁻¹*q) same
    rw [Ti] at r
    simp only [Rat.div_def] at r
    grind

end BHPT.AtomPrep
