module
public import BHPT.PathCaseAOldHostDegree

@[expose] public section

namespace BHPT.AtomPrep.Parity.Program
open Decomp Coins PinMerge FamilyAnchorState AtomDecomposition PinColor Nibble PinSample
open FamilyAnchorState.NativeAnchorRun (loadBits loadMultiple)
variable {v g K l w c n : Nat} {F : Family g} {W : Batch F} (S : Program W K w l v)
    (X : S.D.Scaffold v)

/-- The genuine weighted scaffold history already controls the
nonhub-degree injection before the first fresh step. -/
theorem path_old_degree_skeleton (k0 : 0<K) (w0 : 0<w) (v0 : 0<v)
    (weights : ∀ y,(X.oldPaid (fun i x=>K*(W.family i).graph.degree x) [y]:Rat)≤
      (7/(w:Rat))*(v:Rat)+1) (y : Fin v) :
    X.oldPaid (nonhubDegrees S.D) [y]≤8*v := by
  have p : X.oldPaid (nonhubDegrees S.D) [y]≤X.oldPaid (fun i x=>K*(W.family i).graph.degree x) [y] := by
    unfold Scaffold.oldPaid
    apply DegreeLedger.sum_map_le
    intro x _
    split
    · unfold sitePrice nonhubDegrees nonhubWeights
      split
      · exact Nat.le_mul_of_pos_left _ k0
      · exact Nat.zero_le _
    · exact Nat.le_refl _
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul,Rat.natCast_ofNat]
  have q := Rat.le_trans (Rat.natCast_le_natCast.mpr p) (weights y)
  have pos := Rat.natCast_pos.mpr w0
  have w1 : (1:Rat)≤(w:Rat) := Rat.natCast_le_natCast.mpr (show 1≤w from w0)
  have d : (7:Rat)/(w:Rat)≤7 := by
    apply Rat.le_of_mul_le_mul_right _ pos
    rw [Rat.div_mul_cancel (Rat.ne_of_gt pos)]
    exact Rat.le_trans (show (7:Rat)≤7*1 by simp)
      (Rat.mul_le_mul_of_nonneg_left w1 (by decide))
  have h := Rat.mul_le_mul_of_nonneg_right d (Rat.natCast_nonneg (a:=v))
  have v1 : (1:Rat)≤(v:Rat) := Rat.natCast_le_natCast.mpr (show 1≤v from v0)
  grind

variable {Y : List (Fin v)} {r : Nat} (B : FrozenHubCopies X.hub (X.actualPinPool Y r))
    {q : List (List B.Copy)} (paid : Joint B.stock q)
    {O : Fin g→List (Fin v)} {E : List (Edge v)} (A : NativeAnchorState S.D v O E)
    (empty : ∀ i,(A.cur.A i).1=0) (keep : X.extendsOld (B.allocation paid) A.cur.label)

include empty keep in
theorem path_old_nonhub_exact (y : Fin v) :
    A.cur.measuredWeight (nonhubDegrees S.D) [y]=X.oldPaid (nonhubDegrees S.D) [y]+
      PinSample.fibreSum ((B.fixedScores (S.pathDegreePins X) y).map Prod.snd) q := by
  rw [B.real_fixed_score paid,pathDegreePins]
  have recd := X.old_target (B.allocation paid) S.path_degree_off y
  unfold Scaffold.oldPaid
  simp only [List.mem_singleton]
  rw [←recd,measuredWeight,Orientation.series_map,Orientation.series_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [measuredRow,empty,AnchorTopology.placedIDs,List.take_zero,List.append_nil]
  change ((S.D i).old.map (fun a=>if A.cur.label i a∈[y] then nonhubDegrees S.D i a else 0)).sum=_
  apply congrArg List.sum
  apply List.map_congr_left
  intro a h
  simp only [keep i a h,List.mem_singleton,eq_comm]

variable {c₀ : Nat} (logs : 16≤v.log2) (sc : AnchorScale w K v) (c0 : 0<c₀)
    (drift : ∀ y,B.fixedDrift (S.pathDegreePins X) y≤(c₀:Rat)*(v:Rat))

noncomputable def pathOldHostDegreeAlarms : List (PinSample.Alarm B.stock) :=
  B.degreePinMenu (S.pathDegreePins X) logs c0 (S.path_degree_pin_width X logs sc) drift

theorem path_old_host_degree_alarms_fee :
    ((S.pathOldHostDegreeAlarms X B logs sc c0 drift).map PinSample.Alarm.cost).sum<1/8 := by
  -- Exact numerical price uses one test per y; clipping changes no cost.
  have h := (show 0<(2:Rat)^loadBits v from Rat.pow_pos (by decide))
  have d : 16*(v:Rat)<(2:Rat)^loadBits v := by
    have t := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n:=v)) (by decide : 0<16)
    have eq : 2^loadBits v=16*2^(v.log2+1) := by
      rw [show loadBits v=4+(v.log2+1) by unfold loadBits;omega,Nat.pow_add]
    rw [←eq] at t
    simpa only [Rat.natCast_pow,Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_lt_natCast.mpr t
  have mesh : (v:Rat)*(1/(2:Rat)^loadBits v)<1/16 := by
    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt h)
    rw [Rat.mul_assoc (v:Rat),Rat.div_mul_cancel (Rat.ne_of_gt h)]
    grind
  simp only [pathOldHostDegreeAlarms,FrozenHubCopies.degreePinMenu,List.map_map,Function.comp_def,
    FrozenHubCopies.degreePinAlarm,rat_sum_const,List.length_finRange]
  grind

include empty keep in
theorem path_old_host_degree_alarms_paid
    (skel : ∀ y,X.oldPaid (nonhubDegrees S.D) [y]≤8*v)
    (pass : ∀ a∈S.pathOldHostDegreeAlarms X B logs sc c0 drift,a.signal q=false) (y : Fin v) :
    A.cur.measuredWeight (nonhubDegrees S.D) [y]≤(8+loadMultiple c₀)*v := by
  rw [S.path_old_nonhub_exact X B paid A empty keep y,Nat.add_mul]
  exact Nat.add_le_add (skel y)
    (Nat.le_of_lt (B.degree_pin_pass _ logs c0 (S.path_degree_pin_width X logs sc) drift pass y))

end BHPT.AtomPrep.Parity.Program
