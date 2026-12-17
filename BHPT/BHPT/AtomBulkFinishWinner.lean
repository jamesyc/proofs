module
public import BHPT.AtomBulkFinishExposure

@[expose] public section

/-! # One activated hub and one host

Relate the Boolean pin wire to the actual final fibre, with no
prefix truncation. Its raw intensity costs at most one offered
line, not one unit of absolute merge error per queried hub.
-/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor Binary
variable {v g c : Nat}

namespace BulkWinner

def test (h : HubPlacement v g) (y : Fin v) (e : BulkLine v g) : Bool :=
  rosterHubTest h e && decide (guestSlotPort h.guest y=right e)

theorem local_test (h : HubPlacement v g) (y : Fin v) (e : BulkLine v g)
    (m : test h y e=true) : touch (guestSlotPort h.guest y) e :=
  .inr (of_decide_eq_true (Bool.and_eq_true_iff.mp m).2)

def wire (h : HubPlacement v g) (y : Fin v) (tag : Fin c) : BulkWire v g c :=
  .pin (guestSlotPort h.guest y) tag (test h y) (local_test h y)

theorem pair (h : HubPlacement v g) (y : Fin v) (tag : Fin c) :
    (wire h y tag).pair=(.inr h.guest,.inl y) := by
  change atomPair (literalPort (guestSlotPort h.guest y))=_
  rw [guest_slot_literal]
  rfl

variable (P : BulkPaint v g c) (d : Nat) (k : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize P k)→Bool)

/-- The numerator uses *all* selected indices in the fibre.
Coordinate y is a physical host, never an ordinal in the fibre. -/
noncomputable def occupied (h : HubPlacement v g) (y : Fin v) : Rat :=
  indicator ((nativeHubSelectedCopies P.bank P.rounds d k ω h).any fun j =>
    decide (guestSlotPort h.guest y=right ((P.bank.prepared P.rounds k).colored[j.val].1)))

theorem observed (h : HubPlacement v g) (y : Fin v) (tag : Fin c)
    (σ : BulkTape v g c) :
    (BulkWire.late P d k ω (wire h y tag)).eval σ=occupied P d k ω h y := by
  unfold occupied nativeHubSelectedCopies
  simp only [wire,BulkWire.late,BulkWire.middle,groupOccupied,markCopies,test]
  apply congrArg indicator
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_filter,Bool.and_eq_true_iff]
  grind

theorem at_tip (home : Fin g→Fin v→Prop) (names : P.bank.named home)
    (h : HubPlacement v g) (y : Fin v) :
    occupied P d k ω h y=
      indicator ((nativeHubSelectedCopies P.bank P.rounds d k ω h).any fun j =>
        decide ((P.bank.fiberName home names P.rounds k j).tip=y)) := by
  let L := P.bank.prepared P.rounds k
  let f := P.bank.fiberName home names P.rounds k
  have hit (j : Fin L.colored.length)
      (m : j∈nativeHubSelectedCopies P.bank P.rounds d k ω h) :
      guestSlotPort h.guest y=right (L.colored[j.val].1) ↔ (f j).tip=y := by
    have r := (List.mem_filter.mp (List.mem_filter.mp m).1).2
    change rosterHubTest h L.colored[j.val].1=true at r
    have line : L.colored[j.val].1=pinLine (f j) :=
      P.bank.fiber_name_line home names P.rounds k j
    rw [line] at r ⊢
    simp only [rosterHubTest,pin_line_source,decide_eq_true_eq,Option.some.injEq] at r
    have gg : (f j).guest=h.guest := (Prod.mk.inj r).1
    constructor
    · intro a
      have b := congrArg literalPort a
      rw [guest_slot_literal,literal_right] at b
      exact (Prod.mk.inj (Sum.inr.inj b)).2.symm
    · intro a
      change guestSlotPort h.guest y=guestSlotPort (f j).guest (f j).tip
      rw [a,gg]
  unfold occupied
  apply congrArg indicator
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨j,m,a⟩ => ⟨j,m,(hit j m).mp a⟩,
    fun ⟨j,m,a⟩ => ⟨j,m,(hit j m).mpr a⟩⟩

theorem nonnegative (h : HubPlacement v g) (y : Fin v) :
    0≤occupied P d k ω h y := by
  unfold occupied indicator
  split <;> decide

/-- Independence of the two sampled ports is used only before
the merge. The post-merge price here is a deterministic domination. -/
theorem mean_le (h : HubPlacement v g) (y : Fin v) (tag : Fin c)
    (p : Rat) (u : P.keepRate=fun _ => p) (p0 : 0≤p) (p1 : p≤1) :
    BulkWire.prediction P (wire h y tag)≤BulkWire.allow P (wire h y tag) := by
  have q := BulkWire.pin_mean P p u (guestSlotPort h.guest y) tag
    (test h y) (local_test h y)
  unfold wire
  rw [q]
  have r := Rat.mul_le_mul_of_nonneg_right p1 p0
  rw [Rat.one_mul] at r
  have b := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans r p1)
    (BulkWire.allow_nonneg P (wire h y tag))
  rw [Rat.one_mul] at b
  exact b

end BulkWinner

structure BulkHubOffer (P : BulkPaint v g c) (H : List (HubPlacement v g)) where
  mask : HubPlacement v g→Fin v→Bool
  profile : Fin v→Fin v→Rat
  upper : Rat
  upper0 : 0≤upper
  order : 0<v
  active : ∀ h∈H,0<h.pins
  unique : (H.map hubKey).Nodup
  named : P.bank.named (rosterHome H)
  lines : P.bank.lines=(rosterPins H mask).map RosterPin.line
  mass : ∀ a∈rosterPins H mask,P.bank.mass a.line=rosterBase profile a.hub a.tip
  limit : ∀ h∈H,∀ y,mask h y=true→profile h.site y≤upper

namespace BulkHubOffer
variable {P : BulkPaint v g c} {H : List (HubPlacement v g)} (A : BulkHubOffer P H)

def price : Rat := P.bank.scale*A.upper/(v:Rat)

theorem price0 : 0≤A.price := Rat.mul_nonneg (Rat.mul_nonneg P.bank.scale_nonneg A.upper0)
  (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr A.order)))

include A in
theorem singleton (h : HubPlacement v g) (y : Fin v) :
    (P.bank.lines.filter (BulkWinner.test h y)).length≤1 := by
  let T := BulkWinner.test h y
  have nd : P.bank.lines.Nodup := by
    rw [A.lines]
    exact roster_pin_lines_unique H A.mask A.unique
  have single : (P.bank.lines.filter T).length≤1 := by
    by_cases z : P.bank.lines.filter T=[]
    · rw [z]; exact Nat.zero_le _
    obtain ⟨x,mx⟩ := List.exists_mem_of_ne_nil _ z
    have q : P.bank.lines.filter T ⊆ [x] := by
      intro z mz
      obtain ⟨zm,zt⟩ := List.mem_filter.mp mz
      obtain ⟨xm,xt⟩ := List.mem_filter.mp mx
      exact List.mem_singleton.mpr (same_hub_touch_same_line P.bank (rosterHome H) A.named h
        (guestSlotPort h.guest y) zm xm (Bool.and_eq_true_iff.mp zt).1
        (Bool.and_eq_true_iff.mp xt).1 (BulkWinner.local_test _ _ _ zt)
        (BulkWinner.local_test _ _ _ xt))
    exact List.Nodup.length_le_of_subset (nd.filter _) q
  exact single

theorem fee_identity (h : HubPlacement v g) (m : h∈H) (y : Fin v) :
    ((P.bank.lines.filter (BulkWinner.test h y)).map P.bank.mass).sum=
      targetCredit A.mask (rosterBase A.profile) h y := by
  let L := P.bank.lines.filter (BulkWinner.test h y)
  have src (e) (em : e∈L) :
      h.site≠y ∧ A.mask h y=true ∧ P.bank.mass e=rosterBase A.profile h y := by
    obtain ⟨a,pa⟩ := List.mem_filter.mp em
    rw [A.lines] at a
    obtain ⟨t,tm,rfl⟩ := List.mem_map.mp a
    obtain ⟨th,tp⟩ := Bool.and_eq_true_iff.mp pa
    have hub := roster_key_reflect H A.unique (mem_roster_pins.mp tm).1 m
      ((tested_roster_hub h t).mp th)
    have eq := congrArg literalPort (of_decide_eq_true tp)
    change literalPort (guestSlotPort h.guest y)=literalPort (right (pinLine t.name)) at eq
    rw [guest_slot_literal,literal_right] at eq
    have tip : t.tip=y := (Prod.mk.inj (Sum.inr.inj eq)).2.symm
    rw [A.mass t tm,←hub,←tip]
    exact ⟨t.distinct,(mem_roster_pins.mp tm).2,rfl⟩
  unfold targetCredit
  split
  next pair =>
    obtain ⟨ne,allowed⟩ := pair
    let a : RosterPin v g := ⟨h,y,ne⟩
    have seen : a.line∈L := List.mem_filter.mpr ⟨by
      rw [A.lines]; exact List.mem_map.mpr ⟨a,mem_roster_pins.mpr ⟨m,allowed⟩,rfl⟩,
      Bool.and_eq_true_iff.mpr ⟨(tested_roster_hub h a).mpr rfl,decide_eq_true rfl⟩⟩
    have s : L.length≤1 := A.singleton h y
    have l : L.length=1 := Nat.le_antisymm s (List.length_pos_of_mem seen)
    have eq : L.map P.bank.mass=L.map (fun _ => rosterBase A.profile h y) :=
      List.map_congr_left (fun e em => (src e em).2.2)
    change (L.map P.bank.mass).sum=_
    rw [eq,rat_sum_const,l]
    exact Rat.one_mul _
  next blocked =>
    have none : L=[] := List.eq_nil_iff_forall_not_mem.mpr (fun e em =>
      blocked ⟨(src e em).1,(src e em).2.1⟩)
    change (L.map P.bank.mass).sum=0
    rw [none]
    rfl

theorem expected (h : HubPlacement v g) (m : h∈H) (y : Fin v) (tag : Fin c)
    (p ζ : Rat) (keep : P.keepRate=fun _ => p) (p0 : 0<p) (p1 : p≤1)
    (z : 0≤1+ζ) (scale : P.bank.scale=inflation p ζ) :
    Box (BulkWire.prediction P (BulkWinner.wire h y tag)-
      (1+ζ)*targetCredit A.mask (rosterBase A.profile) h y)
      (1/((2^P.rounds:Nat):Rat)) := by
  have b := pin_bank_protected_mean_error P.bank P.rounds p ζ p0 p1 z scale
    (BulkWinner.test h y) (allNativePorts v g) (addresses_nodup ..)
    (fun _ _ => address_mem _)
  rw [A.fee_identity h m y] at b
  have q := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (A.singleton h y))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr
      (Nat.pow_pos (n := P.rounds) (by decide : 0<2)))))
  unfold BulkWire.prediction
  rw [keep]
  exact b.weaken q

theorem one (h : HubPlacement v g) (m : h∈H) (y : Fin v) (tag : Fin c) :
    (h.pins:Rat)⁻¹*BulkWire.allow P (BulkWinner.wire h y tag)≤A.price := by
  let T := BulkWinner.test h y
  have single : (P.bank.lines.filter T).length≤1 := A.singleton h y
  have pay := installed_hub_width_amplifier P.bank H A.mask A.profile h (A.active h m)
    A.order A.unique m A.upper A.lines A.mass (A.limit h m)
  have bill := hub_forecast_weight_upper P.bank P.rounds T (fun _ => true)
    (h.pins:Rat)⁻¹ A.price
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (A.active h m)))) A.price0
    (fun e eH et => pay e eH (Bool.and_eq_true_iff.mp et).1)
  have slots := Rat.natCast_le_natCast.mpr single
  change ((P.bank.lines.filter T).length:Rat)≤1 at slots
  have r := Rat.mul_le_mul_of_nonneg_right slots A.price0
  rw [Rat.one_mul] at r
  exact Rat.le_trans bill r

end BulkHubOffer
end BHPT.AtomPrep.PinMerge
