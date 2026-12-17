module
public import BHPT.AtomDecompAHmargin

@[expose] public section

/-! Transition ceilings from the full repaired joint, including
reverse orientations, with a single explicit sampling rate. -/
namespace BHPT.AtomPrep.EdgeLaw.Envelope
open Coins Nibble Binary
variable {v : Nat} {J : EdgeLaw v} {κ M p : Rat} (L : J.Envelope κ M)

include L in
theorem turn (sense : Bool) : (J.orient sense).Envelope κ M := by
  cases sense
  · exact ⟨L.right,L.left,fun x y => L.joint y x⟩
  exact L

theorem wide (m1 : 1≤M) (k0 : 0<κ) (k1 : κ≤1) (p0 : 0≤p)
    (scale : 2*M≤(v:Rat)*p*κ) : 2-κ≤(v:Rat)*p := by
  have x := Rat.mul_le_mul_of_nonneg_left k1
    (Rat.mul_nonneg (show (0:Rat)≤v from Rat.natCast_nonneg) p0)
  grind

include L in
theorem trials (v0 : 0<v) (m1 : 1≤M) (k0 : 0<κ) (k1 : κ≤1) (p0 : 0≤p)
    (scale : 2*M≤(v:Rat)*p*κ) : TrialBounds J p where
  order_pos := v0
  point b x := by
    have j := Rat.natCast_pos.mpr v0
    apply Rat.le_of_mul_le_mul_right _ j
    unfold EdgeLaw.onHost
    rw [Rat.div_mul_cancel (Rat.ne_of_gt j),Rat.mul_comm p]
    exact Rat.le_trans ((L.turn b).left x).2 (wide m1 k0 k1 p0 scale)
  transition b x y := by
    have e := L.turn b
    have j := Rat.mul_pos (Rat.natCast_pos.mpr v0) ((J.orient b).first_pos x)
    apply Rat.le_of_mul_le_mul_right _ j
    unfold EdgeLaw.forward
    rw [Rat.div_mul_cancel (Rat.ne_of_gt j),←Rat.mul_assoc,Rat.mul_comm p]
    exact Rat.le_trans (Rat.le_trans (e.joint x y) scale)
      (Rat.mul_le_mul_of_nonneg_left (e.left x).1 (Rat.mul_nonneg Rat.natCast_nonneg p0))

def amp (κ M : Rat) := 2*M/κ

def rate (v : Nat) (κ M : Rat) := amp κ M/(v:Rat)

theorem exact_amp (v0 : 0<v) : (v:Rat)*rate v κ M=amp κ M := by
  rw [rate,Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))]

theorem rate0 (v0 : 0<v) (k0 : 0<κ) (m1 : 1≤M) : 0≤rate v κ M := by
  exact Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (show 0≤M by grind))
      (Rat.le_of_lt (Rat.inv_pos.mpr k0)))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))

theorem exact_scale (v0 : 0<v) (k0 : 0<κ) : 2*M=(v:Rat)*rate v κ M*κ := by
  rw [exact_amp v0,amp,Rat.div_mul_cancel (Rat.ne_of_gt k0)]

include L in
theorem exact_trials (v0 : 0<v) (m1 : 1≤M) (k0 : 0<κ) (k1 : κ≤1) :
    TrialBounds J (rate v κ M) :=
  L.trials v0 m1 k0 k1 (rate0 v0 k0 m1) (by rw [←exact_scale v0 k0]; exact Rat.le_refl)

end BHPT.AtomPrep.EdgeLaw.Envelope
