module
public import BHPT.TerminalPhysicalPinColumn
public import BHPT.TerminalMarkedPinEnroll

@[expose] public section

/-! # Singleton degree ledger on the actual ordered pin allocation

An upper test per host, declared before any ordered hub injection.
The width is paid per source ID because a legal fibre hits a fixed tip
at most once. The number of hubs is not a structural coefficient. -/

namespace BHPT.AtomPrep.PinMerge.FrozenHubCopies
open Coins Nibble PinSample FamilyAnchorState.NativeAnchorRun
variable {v g C : Nat} {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
  (B : FrozenHubCopies H M)

private theorem degree_pin_scale (big : 16≤v.log2) (C0 : 0<C) :
    let d := loadBits v
    let b := v/d
    let s := (2*(b:Rat))⁻¹
    let n := 4*C*d+1
    0≤s ∧ (b:Rat)*s≤1/2 ∧ 1≤((2*b:Nat):Rat)*s ∧
      4*s*((C:Rat)*(v:Rat))+1≤(n:Rat) ∧ 2*b*(n+d)≤loadMultiple C*v := by
  intro d b s n
  obtain ⟨d0,dv,_⟩ := degree_load_bits big
  have bp : 0<2*(b:Rat) := Rat.mul_pos (by decide)
    (Rat.natCast_pos.mpr (Nat.div_pos dv d0))
  have s0 : 0≤s := Rat.le_of_lt (Rat.inv_pos.mpr bp)
  have bs : 2*(b:Rat)*s=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt bp)
  refine ⟨s0,by grind,by rw [Rat.natCast_mul,Rat.natCast_ofNat,bs];exact Rat.le_refl,?_,?_⟩
  · have lim : v≤2*b*d := by
      have a := Nat.lt_mul_div_succ v d0
      have x := Nat.mul_le_mul_left (loadBits v) (Nat.div_pos dv d0)
      rw [Nat.mul_add,Nat.mul_one] at a
      rw [Nat.mul_one] at x
      rw [Nat.mul_assoc,Nat.mul_comm b]
      change v≤2*(loadBits v*(v/loadBits v))
      omega
    have r := Rat.natCast_le_natCast.mpr lim
    rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at r
    have t := Rat.mul_le_mul_of_nonneg_left r s0
    rw [←Rat.mul_assoc,Rat.mul_comm s (2*(b:Rat)),bs,Rat.one_mul] at t
    have p := Rat.mul_le_mul_of_nonneg_left t (Rat.natCast_nonneg (a:=C))
    unfold n
    rw [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_ofNat]
    grind
  · have room : n+d≤(8*C+1)*d := by
      have h : 0<C*d := Nat.mul_pos C0 d0
      unfold n
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc]
      omega
    apply Nat.le_trans (Nat.mul_le_mul_left _ room)
    rw [show 2*b*((8*C+1)*d)=loadMultiple C*(b*d) by unfold loadMultiple;ac_rfl]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

variable (w : SourceWeights H) (big : 16≤v.log2) (C0 : 0<C)
    (width : ∀ h j,w h j≤v/loadBits v)
    (drift : ∀ y,B.fixedDrift w y≤(C:Rat)*(v:Rat))

noncomputable def degreePinAlarm (y : Fin v) : Alarm B.stock where
  signal L := decide (loadMultiple C*v ≤ fibreSum ((B.fixedScores w y).map Prod.snd) L)
  cost := 1/(2:Rat)^loadBits v
  rare := by
    let s := (2*((v/loadBits v:Nat):Rat))⁻¹
    obtain ⟨s0,bound,rise,mean,target⟩ := degree_pin_scale big C0
    have small : ∀ f∈B.fixedScores w y,∀ L,f.1.Legal L→(f.2 L:Rat)*s≤1/2 := by
      intro f m L law
      obtain ⟨h,_,rfl⟩ := List.mem_map.mp m
      have u := B.fixed_credit_width h (w h) y L law (v/loadBits v) (width h)
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr u) s0) bound
    have h := joint_dyadic_tail (B.fixedScores w y) s s0 _ _ _ _ small
      (by rw [B.fixed_drift];exact Rat.le_trans (rat_add_le
        (Rat.mul_le_mul_of_nonneg_left (drift y) (Rat.mul_nonneg (by decide) s0))
        Rat.le_refl) mean) rise target
    rw [B.fixed_stock] at h
    have p : 0<(2:Rat)^loadBits v := Rat.pow_pos (by decide)
    apply Rat.le_of_mul_le_mul_right _ p
    rw [Rat.div_mul_cancel (Rat.ne_of_gt p),Rat.mul_comm]
    exact h

noncomputable def degreePinMenu : List (Alarm B.stock) :=
  (List.finRange v).map (B.degreePinAlarm w big C0 width drift)

theorem degree_pin_room (rest : List (Alarm B.stock)) (fee : (rest.map PinSample.Alarm.cost).sum<21/32) :
    (((B.degreePinMenu w big C0 width drift)++rest).map PinSample.Alarm.cost).sum<23/32 := by
  have p : 0<(2:Rat)^loadBits v := Rat.pow_pos (by decide)
  have x : 16*(v:Rat)<(2:Rat)^loadBits v := by
    have h := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n:=v)) (by decide : 0<16)
    have eq : 2^loadBits v=16*2^(v.log2+1) := by
      rw [show loadBits v=4+(v.log2+1) by unfold loadBits;omega,Nat.pow_add]
    rw [←eq] at h
    simpa only [Rat.natCast_pow,Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_lt_natCast.mpr h
  have mesh : (v:Rat)*(1/(2:Rat)^loadBits v)<1/16 := by
    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt p)
    rw [Rat.mul_assoc (v:Rat),Rat.div_mul_cancel (Rat.ne_of_gt p)]
    grind
  rw [List.map_append,List.sum_append]
  simp only [degreePinMenu,List.map_map,Function.comp_def,degreePinAlarm,
    rat_sum_const,List.length_finRange]
  grind

theorem degree_pin_pass {q : List (List B.Copy)}
    (pass : ∀ a∈B.degreePinMenu w big C0 width drift,a.signal q=false) (z : Fin v) :
    fibreSum ((B.fixedScores w z).map Prod.snd) q<loadMultiple C*v :=
  Nat.lt_of_not_ge (of_decide_eq_false (pass _ (List.mem_map.mpr ⟨z,List.mem_finRange _,rfl⟩)))

end BHPT.AtomPrep.PinMerge.FrozenHubCopies
