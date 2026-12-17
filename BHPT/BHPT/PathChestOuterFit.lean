module
public import BHPT.PathChestOuterCounts

@[expose] public section

/-! Scalar margins for paying every D edge and guest slot on the original
graph. The first term charges each arm at the anchor, the second inside
the arm. The two internal positions share the same joint-free statistic. -/
namespace BHPT.PathCase.StageG.Arm
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (D : DBook I L G j q)

local notation "V" => Fin (hostOrder b)

structure Fit (j q : Nat) (w d l h ρ κ e f T r o a χ z : Rat) : Prop where
  w0 : 0<w
  d0 : 0<d
  l0 : 0<l
  h0 : 0<h
  χ0 : 0≤χ
  z0 : 0≤z
  edgeLo : 1-ρ-e≤one w d l h*(2*(o+f*T*(j:Rat))-2*(a+r)) +
    two w d l h*(2*(χ*(f*f*(j:Rat)))-2*((j:Rat)*z+χ*r))
  edgeHi : one w d h l*(2*(o+f*T*(j:Rat))+2*(a+r)) +
    two w d h l*(2*(χ*(f*f*(j:Rat)))+2*((j:Rat)*z+χ*r))≤1-ρ+e
  slotLo : 1-κ-e≤((2*q:Nat):Rat)*bare w d l h + one w d l h*(χ-z)
  slotHi : ((2*q:Nat):Rat)*bare w d h l + one w d h l*(χ+z)≤1-κ+e

private theorem price {w d l h : Rat} (w0 : 0<w) (d0 : 0<d) (l0 : 0<l) (h0 : 0<h)
    (n t : Nat) : 0≤Chain.lockPrice 0 w d l h n t := by
  unfold Chain.lockPrice
  rw [Rat.div_def]
  exact Rat.le_of_lt (Rat.mul_pos (Rat.pow_pos l0)
    (Rat.inv_pos.mpr (Rat.mul_pos (Rat.pow_pos h0)
      (Rat.mul_pos (Rat.pow_pos w0) (Rat.pow_pos d0)))))

private theorem scale_two {u v c r A B : Rat}
    (a : Near u c r) (b : Near v c r) (A0 : 0≤A) (B0 : 0≤B) :
    A*(2*c-2*r)≤A*(u+v) ∧ B*(u+v)≤B*(2*c+2*r) := by
  obtain ⟨au,ad⟩ := a
  obtain ⟨bu,bd⟩ := b
  exact ⟨Rat.mul_le_mul_of_nonneg_left (by grind only) A0,
    Rat.mul_le_mul_of_nonneg_left (by grind only) B0⟩

private theorem plus {a b c d : Rat} (x : a≤b) (y : c≤d) : a+c≤b+d := by grind only

theorem paid_gates {before : Role → Rat} {w d l h ρ κ e f r o a χ z : Rat}
    (live : Live L G) (x0 : before .x=f) (y0 : before .y=f)
    (rows : actualRows L D.pending (freeWalls D) before r)
    (obs : Observation D o a χ z) (fit : Fit j q w d l h ρ κ e f (before .z) r o a χ z) :
    Gates D w d l h ρ κ e := by
  have lo := price fit.w0 fit.d0 fit.l0 fit.h0
  have hi := price fit.w0 fit.d0 fit.h0 fit.l0
  constructor
  · intro E he
    have adj : G.Adj E.low E.high := ⟨E,he,.inl ⟨rfl,rfl⟩⟩
    have pins := scale_two (pin_count D live x0 y0 rows obs adj)
      (pin_count D live x0 y0 rows obs (G.adj_symm adj)) (lo 1 1) (hi 1 1)
    have both := both_count D live x0 y0 rows obs fit.χ0 fit.z0 E he
    have joint := scale_two (both _ (.inl rfl)) (both _ (.inr rfl)) (lo 2 2) (hi 2 2)
    rw [physical_invoice,physical_invoice D w d h l]
    exact ⟨Rat.le_trans fit.edgeLo (plus pins.1 joint.1),
      Rat.le_trans (plus pins.2 joint.2) fit.edgeHi⟩
  · intro i x hx
    obtain ⟨u,v⟩ := obs.hits i x hx
    have small : χ-z≤neighbors D i x := by grind only
    rw [slot_invoice D w d l h i x hx,slot_invoice D w d h l i x hx]
    exact ⟨Rat.le_trans fit.slotLo
      (plus Rat.le_refl (Rat.mul_le_mul_of_nonneg_left small (lo 1 1))),
      Rat.le_trans (plus Rat.le_refl (Rat.mul_le_mul_of_nonneg_left u (hi 1 1))) fit.slotHi⟩

end BHPT.PathCase.StageG.Arm
