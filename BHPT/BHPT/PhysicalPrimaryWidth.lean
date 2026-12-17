module
public import BHPT.PhysicalPinLowAlarm

@[expose] public section

/-! Load sensitivity matters: for the primary ledger the literal
one-fibre width may grow as v/log³v.  The chord bound spends this
width only log v times. The accuracy parameter s and the concentration
tilt m may be fixed before the final polylogarithmic lower cutoff. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Coins Nibble PinMerge PinColor FamilyAnchorState NativeAnchorRun
variable {v g K w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    (X : U.Scaffold v) (R : D.Expansion)
    {L : Fin g→Nat} (cost : D.Costed w v L) (dom : D.Recrop U)
    (price : U.RowPrice (U.tariff []) v v (5*K) (12*v)) (big : 16≤v.log2)

def chordWidth (v K : Nat) := 5*K*v/v.log2^3 + 1

include cost dom price big in
theorem primary_chord_width (h : X.HostHub) (j : Fin h.val.pins) :
    X.pinRow R.primaryWeight h j≤chordWidth v K := by
  have old := List.mem_append_right (U (X.pinSite h j).1).skeleton (X.pin_site_original h j)
  have l := primary_fit cost dom R ⟨0,price.unit_pos⟩ price
  have a := l.peak (X.pinSite h j).1 (X.pinSite h j).2 (List.mem_append_left _ old)
  exact Nat.le_trans ((Nat.le_div_iff_mul_le (Nat.pow_pos (by omega : 0<v.log2))).mpr a)
    (Nat.le_succ _)

include big in
theorem chord_debit (K m s : Nat) (room : (5*K+1)*(14*m+2)*s≤v.log2^2) :
    chordWidth v K*(m*dyadicOrder v 4+2)*s≤v := by
  have v0 : v≠0 := by intro h;rw [h,Nat.log2_zero] at big;omega
  have cube : v.log2^3≤v := by
    have t := cube_below_binary (v.log2-16)
    rw [Nat.sub_add_cancel big] at t
    exact Nat.le_trans t ((Nat.le_log2 v0).mp (Nat.le_refl _))
  have width : chordWidth v K*v.log2^3≤(5*K+1)*v := by
    unfold chordWidth
    rw [Nat.add_mul,Nat.one_mul,Nat.add_mul (5*K) 1 v,Nat.one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) cube
  have step : m*dyadicOrder v 4+2≤(14*m+2)*v.log2 := by
    have a := Nat.mul_le_mul_left m (by unfold dyadicOrder;omega : dyadicOrder v 4≤14*v.log2)
    rw [←Nat.mul_assoc,Nat.mul_comm m 14] at a
    rw [Nat.add_mul];omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by omega : 0<v.log2) (n:=2))
  calc
    _ ≤ chordWidth v K*((14*m+2)*v.log2)*s*v.log2^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ step))
    _ = chordWidth v K*v.log2^3*((14*m+2)*s) := by
      rw [Nat.pow_succ _ 2]
      ac_rfl
    _ ≤ (5*K+1)*v*((14*m+2)*s) := Nat.mul_le_mul_right _ width
    _ = v*((5*K+1)*(14*m+2)*s) := by ac_rfl
    _ ≤ v*v.log2^2 := Nat.mul_le_mul_left _ room

include big in
theorem chord_afford (K m s Q : Nat) (s0 : 0<s) (tilt : Q*s≤m)
    (room : (5*K+1)*(14*m+2)*s≤v.log2^2) :
    FrozenHubCopies.chordFee v (chordWidth v K) m ((Q:Rat)*(v:Rat))≤2*((v:Rat)/(s:Rat)) := by
  have s' := Rat.natCast_pos.mpr s0
  have one := Rat.natCast_le_natCast.mpr (chord_debit big K m s room)
  rw [Rat.natCast_mul] at one
  have t := Rat.natCast_le_natCast.mpr tilt
  rw [Rat.natCast_mul] at t
  have p : 0<(m:Rat)+1 := by have h:=Rat.natCast_nonneg (a:=m);grind only
  have two : (Q:Rat)*(v:Rat)/((m:Rat)+1)*(s:Rat)≤(v:Rat) := by
    apply Rat.le_of_mul_le_mul_right _ p
    rw [Rat.mul_assoc,Rat.mul_comm (s:Rat),←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt p)]
    have q := Rat.mul_le_mul_of_nonneg_left t (Rat.natCast_nonneg (a:=v))
    have v' := Rat.natCast_nonneg (a:=v)
    grind only
  apply Rat.le_of_mul_le_mul_right _ s'
  rw [Rat.mul_assoc 2,Rat.div_mul_cancel (Rat.ne_of_gt s'),FrozenHubCopies.chordFee,Rat.add_mul]
  grind only

end BHPT.AtomPrep.AtomDecomposition.Scaffold
