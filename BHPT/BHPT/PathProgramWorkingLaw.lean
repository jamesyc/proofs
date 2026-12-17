module
public import BHPT.PathProgramTiltBudget

@[expose] public section

namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open PTilt PathTiltEnvelope
variable {g n c d h v w K k l : Nat}

def pathFillCutoff (w K c : Nat) :=
  bulkGuardCutoff (prepCoeff w K) 10 (5*(1+(primaryMax c+primaryMin c/2))) (primaryMin c/2)

private theorem fill_gap {M b : Rat} {E C j : Nat} (v0 : 0<v)
    (m1 : 1≤M) (b0 : 0<b) (large : bulkGuardCutoff C j (5*(1+M)) b≤v)
    (ep : E≤2^(C*(v.log2.log2+1)^j)) : b/2+5*PinFill.base v E M≤b := by
  have M0 : 0≤5*(1+M) := Rat.mul_nonneg (by decide) (by grind)
  have e := bulk_guard_from_cutoff C j (5*(1+M)) b M0 b0 v
    large E ep
  have a : (E:Rat)*(5*(1+M))≤(E:Rat)*(5*(1+M))*(1+b) := by
    have h := Rat.mul_le_mul_of_nonneg_left (show (1:Rat)≤1+b by grind)
      (Rat.mul_nonneg (Rat.natCast_nonneg (a:=E)) M0)
    simpa only [Rat.mul_one] using h
  have inv0 : 0<(v:Rat)⁻¹ := Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)
  have u := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans a e) (Rat.le_of_lt inv0)
  have mass : (v:Rat)*(v:Rat)⁻¹=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  rw [Rat.mul_assoc (b/4),mass,Rat.mul_one] at u
  have eq : 5*PinFill.base v E M=((E:Rat)*(5*(1+M)))*(v:Rat)⁻¹ := by
    unfold PinFill.base
    simp only [Rat.div_def]
    grind
  rw [eq]
  simp only [Rat.div_def] at u ⊢
  grind

namespace PathOpening
variable {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {G ζ ε π : Rat} (A : PathOpening U P n w K l k G ζ ε π)
    (c0 : 0<c) (cut : pathFillCutoff w K c≤hostOrder n)

abbrev bound (_A : PathOpening U P n w K l k G ζ ε π) :=
  admissionLimit (2*hubQuota w K (hostOrder n))

include c0 cut in
theorem fill :
    prepKappa c+5*PinFill.base (hostOrder n) A.bound (primaryMax c+primaryMin c/2)≤primaryMin c/2 := by
  obtain ⟨p,_,m⟩ := (primary_floor_ranges c0).2.2.2.2
  have q : 0<primaryMin c/2 := Rat.mul_pos p (Rat.inv_pos.mpr (by decide))
  exact fill_gap (Nat.succ_pos _) (by grind only) q cut A.frame.guard.rare

include c0 cut in
theorem base_fill :
    primaryMin c/2+5*PinFill.base (hostOrder n) A.bound (primaryMax c)≤primaryMin c := by
  obtain ⟨p,_,m⟩ := (primary_floor_ranges c0).2.2.2.2
  have q : 0<primaryMin c/2 := Rat.mul_pos p (Rat.inv_pos.mpr (by decide))
  have vp := Rat.inv_pos.mpr (Rat.natCast_pos.mpr (show 0<hostOrder n from Nat.succ_pos _))
  have u := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left (show 1+primaryMax c≤1+(primaryMax c+primaryMin c/2) by grind only)
      (Rat.natCast_nonneg (a:=A.bound))) (Rat.le_of_lt vp)
  have y := A.fill c0 cut
  simp only [prepKappa, PinFill.base,Rat.div_def] at y ⊢
  grind only

noncomputable abbrev R := A.S.expand A.C A.high A.ok

noncomputable def original : SeatPlan A.R (hostOrder n) :=
  let d := (primary_floor_ranges c0).2.2.2.2
  let p : 0<primaryMin c/2 := Rat.mul_pos d.1 (Rat.inv_pos.mpr (by decide))
  { p := EdgeLaw.Envelope.rate (hostOrder n) (primaryMin c/2) (primaryMax c)
    law := fun t => A.J.cutLaw (Nat.succ_pos _) d.1 d.2.1 d.2.2 (A.R.pinType A.X t)
    trials := fun t => A.J.trials (Nat.succ_pos _) d.1 d.2.1 d.2.2 p (A.base_fill c0 cut)
      (A.R.pinType A.X t) }

noncomputable def parents : ParentLaws A.C (hostOrder n) :=
  let d := (primary_floor_ranges c0).2.2.2.2
  A.S.fixedParents A.C A.high A.ok (A.original c0 cut) A.J
    (Nat.succ_pos _) d.1 d.2.1 d.2.2 (A.R.pinType A.X)

noncomputable def normal : EdgeLaw (hostOrder n) :=
  let d := (primary_floor_ranges c0).2.2.2.2
  A.J.cutLaw (Nat.succ_pos _) d.1 d.2.1 d.2.2 none


theorem parent_caps (t : Tip A.C) :
    ((A.parents c0 cut).law t).Envelope (primaryMin c/2) (primaryMax c) :=
  let d := (primary_floor_ranges c0).2.2.2.2
  A.J.envelope (Nat.succ_pos _) d.1 d.2.1 d.2.2 (Rat.mul_pos d.1 (Rat.inv_pos.mpr (by decide)))
    (A.base_fill c0 cut) (A.R.pinType A.X (A.S.locator A.C A.high A.ok t).1)

theorem parent_delta (L : List (Tip A.C)) (y : Fin (hostOrder n)) :
    Box ((A.parents c0 cut).delta L y) (L.length:Rat) := by
  let Y := A.parents c0 cut
  have p := (primary_floor_ranges c0).2.2.2.2.1
  have z : 0<primaryMin c/2 := Rat.mul_pos p (Rat.inv_pos.mpr (by decide))
  have h (t : Tip A.C) : Box (Y.profile t y-1) 1 := by
    have w : (Y.law t).Envelope (primaryMin c/2) (primaryMax c) := A.parent_caps c0 cut t
    have l := w.left y
    have r := w.right y
    rw [ParentLaws.profile]
    split <;> constructor <;> grind only
  unfold ParentLaws.delta
  induction L with
  | nil => simp; constructor <;> grind only
  | cons t L ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
    rw [Rat.add_comm (L.length:Rat)]
    exact (h t).add ih

variable (s : NormalStock n F) (stock : hostBudget n≤162*c*bareStock F P)

noncomputable def input := (A.volume s stock).input (A.normal c0) (A.parents c0 cut)

theorem actual_spine : (A.input c0 cut s stock).spine=A.J.pathSpine := by
  obtain ⟨p,q,m⟩ := (primary_floor_ranges c0).2.2.2.2
  have r : (A.normal c0).joint=(A.J.law none).joint :=
    (A.J.cut_law_all (Nat.succ_pos _) p q m none A.J.normal_all).2.2
  change symmJoint (A.normal c0)=_
  unfold symmJoint RosterJointBook.pathSpine
  rw [r]

theorem actual_bias (x : Fin (hostOrder n)) :
    Box ((A.input c0 cut s stock).endpointBias x) (A.input c0 cut s stock).endMass := by
  have r := A.parent_delta c0 cut (tipList A.C) x
  rw [tip_count] at r
  have p := Rat.natCast_pos.mpr (A.volume s stock).positive
  have q : 0<2*(hostBudget n:Rat) := Rat.mul_pos (by decide) p
  change Box ((A.parents c0 cut).delta (tipList A.C) x/(2*(hostBudget n:Rat)))
      (Volume.fraction (n:=n) (tipsDue A.C))
  unfold Volume.fraction
  obtain ⟨ll,rr⟩ := r
  have c' := Rat.natCast_nonneg (a:=tipsDue A.C)
  constructor <;> apply Rat.le_of_mul_le_mul_right _ q <;>
    rw [Rat.div_mul_cancel (Rat.ne_of_gt q)] <;>
    simp only [Rat.neg_mul,
      Rat.mul_comm 2 (hostBudget n:Rat),←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt p)] <;>
    grind only


theorem tilt_laws :
    let I := A.input c0 cut s stock
    (∀ y,Box (I.shift y) (shiftBound I (primaryMax c+1) I.endMass)) ∧
    (∀ x y,Box (I.tilt x y) (jointBound I (primaryMax c+1) I.endMass)) := by
  let I := A.input c0 cut s stock
  have m := (primary_floor_ranges c0).2.2.2.2.2.2
  have p := Rat.natCast_pos.mpr (A.volume s stock).positive
  have t : 0≤I.endMass := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr p))
  have u : 0≤I.pathMass := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr p))
  refine quantitative I _ _ (by grind only) t (by grind only) ?_ (A.actual_bias c0 cut s stock)
  intro x y
  unfold I
  rw [A.actual_spine c0 cut s stock,RosterJointBook.pathSpine]
  have b := A.J.jointSize none x y
  have b' := A.J.jointSize none y x
  obtain ⟨z,f⟩ := b.add b'
  simp only [Rat.div_def]
  constructor <;> grind only

variable (fine : pathTiltSeed c≤h)

noncomputable def tiltBook : PathJointBook A.J (A.input c0 cut s stock) :=
  PathJointBook.make (A.actual_spine c0 cut s stock) _ _
    (A.tilt_laws c0 cut s stock).1 (A.tilt_laws c0 cut s stock).2
    (A.tilt_space s stock c0 fine _ _).2

include fine in
theorem shallow (x : Fin (hostOrder n)) :
    Box (2*(A.input c0 cut s stock).shift x) (primaryMin c/2) := by
  have t : Box ((A.input c0 cut s stock).shift x) (primaryMin c/32) :=
    ((A.tilt_laws c0 cut s stock).1 x).weaken (A.tilt_space s stock c0 fine _ _).1
  have p := (primary_floor_ranges c0).2.2.2.2.1
  obtain ⟨u,v⟩ := t
  simp only [Rat.div_def] at u v ⊢
  constructor <;> grind only

noncomputable def working : SeatPlan A.R (hostOrder n) :=
  let d := (primary_floor_ranges c0).2.2.2.2
  let q : 0<primaryMin c/2 := Rat.mul_pos d.1 (Rat.inv_pos.mpr (by decide))
  (A.tiltBook c0 cut s stock fine).workingSeatPlan q
    (by have := d.2.1; simp only [Rat.div_def]; grind only)
    (by have := d.2.2; grind only) (Rat.mul_pos q (Rat.inv_pos.mpr (by decide)))
    (A.fill c0 cut) (A.shallow c0 cut s stock fine) A.R A.X


theorem working_caps (a) :
    ((A.working c0 cut s stock fine).law a).Envelope (prepKappa c) (primaryMax c+primaryMin c/2) :=
  let d := (primary_floor_ranges c0).2.2.2.2
  let q : 0<primaryMin c/2 := Rat.mul_pos d.1 (Rat.inv_pos.mpr (by decide))
  (A.tiltBook c0 cut s stock fine).working_envelope q
    (by have := d.2.1; simp only [Rat.div_def]; grind only)
    (by have := d.2.2; grind only) (Rat.mul_pos q (Rat.inv_pos.mpr (by decide)))
    (A.fill c0 cut) (A.shallow c0 cut s stock fine) (A.R.pinType A.X a)

end PathOpening
end BHPT.AtomPrep.Parity
