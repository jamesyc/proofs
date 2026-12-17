module
public import BHPT.PhysicalSquaredGuard

@[expose] public section
namespace BHPT.AtomPrep.Decomp.Stage
open SmallMenu FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion
variable {v w K r D b a m L H j χ c Q : Nat} {τ : Rat}
local notation "guest" => skeletonPerGuest v w K
local notation "shadow" => ((D+1)^r+(b+2*(D+1)^r))
local notation "all" => fullGuard v w K D b a m r
local notation "V" => (v:Rat)

/-! Two independent widths of the same signed ledger. The static
footprint uses one squared guard, not a hierarchy chosen after K. -/
theorem guard_mass {f i : Nat} (v0 : 0<v)
    (estimate : ∀ a₀ : Nat,a₀≤f^2→(a₀:Rat)/V≤τ) (size : i≤f^2) :
    (i:Rat)≤τ*V := by
  have u := Rat.natCast_pos.mpr v0
  have k := Rat.mul_le_mul_of_nonneg_right (estimate i size) (Rat.le_of_lt u)
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt u)] at k

theorem thin_mass (p : 0<L) (wide : L≤v) (price : 2≤τ*(L:Rat)) :
    (thinLoad v L:Rat)≤τ*V := by
  have est := Rat.natCast_le_natCast.mpr (thin_bounds p wide).2.2
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at est
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr p)
  rw [Rat.mul_assoc,Rat.mul_comm V (L:Rat),←Rat.mul_assoc]
  exact Rat.le_trans est (Rat.mul_le_mul_of_nonneg_right price Rat.natCast_nonneg)

theorem meter_mass {k : Nat} (density : 2617≤τ*((2^χ:Nat):Rat))
    (size : k*2^χ≤2617*v*v) : (k:Rat)≤τ*V*V := by
  have s := Rat.natCast_le_natCast.mpr size
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at s
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (Nat.pow_pos (a:=2) (n:=χ) (by decide)))
  have t := Rat.le_trans s (Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right density Rat.natCast_nonneg) Rat.natCast_nonneg)
  exact Rat.le_trans t (by grind only)

theorem stop_mass {h s : Nat} (v0 : 0<v) (p : 0<L) (wide : L≤v)
    (price : 2≤τ*(L:Rat)) (density : 2617≤τ*((2^χ:Nat):Rat))
    (estimate : ∀ a₀ : Nat,a₀≤all^2→(a₀:Rat)/V≤τ)
    (sw : Screen v h χ) (hw : h≤blockSize v χ)
    (ss : Screen v s χ) (hs : s*m≤blockSize v χ) :
    (captureCost v s χ m:Rat)≤τ*V*V ∧ (wideCost v h χ:Rat)≤τ*V*V ∧
    (stopBudget v r D (thinLoad v L) m (wideCost v h χ) (captureCost v s χ m):Rat)≤20*τ*V*V := by
  have parts := guard_parts_big (v:=v) (w:=w) (K:=K) (D:=D) (b:=b) (a:=a) (m:=m) (r:=r)
  have c1 := meter_mass density (wide_scaled v h χ sw hw)
  have c2 := meter_mass density (Nat.le_trans (capture_scaled v s χ m ss hs)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 312≤2617))))
  have c3 := thin_mass p wide price
  have c4 := guard_mass v0 estimate (i:=(D+1)^r+(D+1)^r*m) (by
    rw [Nat.add_comm,←Nat.mul_succ,Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega))
  refine ⟨c2,c1,?_⟩
  unfold stopBudget
  rw [Nat.add_assoc _ ((D+1)^r) _]
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at c4 ⊢
  have subtotal := rat_add_le (rat_add_le c3 c3) c4
  have charge := Rat.mul_le_mul_of_nonneg_right subtotal
    (Rat.mul_nonneg (by decide : (0:Rat)≤6) (Rat.natCast_nonneg (a:=v)))
  exact Rat.le_trans (rat_add_le (rat_add_le charge c1) c2) (by grind only)

end BHPT.AtomPrep.Decomp.Stage
