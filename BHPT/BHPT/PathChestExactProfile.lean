module
public import BHPT.PathChestTriangleSupply

@[expose] public section

namespace BHPT.PathCase
open Engine Linear Engine.Cascade Engine.Measure
variable {b j t P Q r H k a : Nat} {C : Chest b j} {p : Rat} {δ : Role → Rat}
  {L : List (Triangle b)}

/-! A common reference density for the two oriented sides and
the cross arcs. The two free-mask rates need not be the empirical
rates of individual guest rows. -/

structure ChestProfile (b j r P Q : Nat) (p : Rat) (δ : Role → Rat) : Prop where
  arcs : p*b*b = (j:Rat)*r
  pending : δ .z*b = (r:Rat)
  free : δ .x*δ .y*Q = (P:Rat)
  bounds : ∀ c, 0 ≤ δ c ∧ δ c ≤ 1

namespace ChestProfile
variable (h : ChestProfile b j r P Q p δ)
include h

theorem r_small : r ≤ b := by
  apply Rat.natCast_le_natCast.mp
  rw [←h.pending]
  have t := rt (h.bounds .z).2 (Rat.natCast_nonneg (a:=b))
  rw [Rat.one_mul] at t
  exact t

theorem density (s : Bounds t P Q b j r H) : 0 ≤ p ∧ p ≤ 1 := by
  have m := Rat.natCast_pos.mpr s.ledger.positive
  have cap := Rat.mul_pos m m
  have a : p*((b:Rat)*b) = (j:Rat)*r := (Rat.mul_assoc ..).symm.trans h.arcs
  have j0 := Rat.natCast_nonneg (a:=j)
  have r0 := Rat.natCast_nonneg (a:=r)
  have g := Rat.natCast_le_natCast.mpr s.guests
  have k := Rat.natCast_le_natCast.mpr h.r_small
  constructor
  · apply Rat.le_of_mul_le_mul_right _ cap
    rw [Rat.zero_mul,a]; exact Rat.mul_nonneg j0 r0
  · apply Rat.le_of_mul_le_mul_right _ cap
    rw [a,Rat.one_mul];exact multiply g k r0 (Rat.le_of_lt m)

theorem thick (s : Bounds t P Q b j r H) : 1 ≤ ((t*t:Nat):Rat)*p := by
  have z := Rat.natCast_pos.mpr s.ledger.positive
  have q := Rat.natCast_le_natCast.mpr (Nat.mul_le_mul s.guest_floor s.rows_floor)
  simp only [Rat.natCast_mul] at q
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos z z)
  rw [Rat.natCast_mul,Rat.one_mul]
  have d := h.arcs
  calc
    _ ≤ _ := q
    _ = (t:Rat)*t*((j:Rat)*r) := by grind only
    _ = _ := by rw [←d];grind only

theorem free_floor (s : Bounds t P Q b j r H) : 1 ≤ t*(δ .x*δ .y) := by
  have z := Rat.natCast_pos.mpr s.Qpos
  apply Rat.le_of_mul_le_mul_right _ z
  rw [Rat.one_mul,Rat.mul_assoc,h.free,←Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr s.slots_floor

theorem pending_floor (s : Bounds t P Q b j r H) : 1 ≤ t*δ .z := by
  have z := Rat.natCast_pos.mpr s.ledger.positive
  apply Rat.le_of_mul_le_mul_right _ z
  rw [Rat.one_mul,Rat.mul_assoc,h.pending,←Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr s.rows_floor

end ChestProfile

end BHPT.PathCase
