module
public import BHPT.PhysicalPrimaryGeometry

@[expose] public section

/-! One enlargement of the existing guard scale controls products
of any two static footprints, not just each footprint separately.
The wider fanout pays no K-dependent lower-order coefficient. -/
namespace BHPT.AtomPrep.Decomp.Stage
open SmallMenu FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion
variable {v w K r D b a m L H j χ c Q : Nat} {τ : Rat}
local notation "guest" => skeletonPerGuest v w K
local notation "old" => (m*guest)
local notation "shadow" => ((D+1)^r+(b+2*(D+1)^r))
local notation "all" => fullGuard v w K D b a m r
local notation "scale" => GuardScale v w K D b a m r (H*(v.log2.log2+1)^j)

theorem guard_square (v0 : 0<v) (p : 0<L) (τ0 : 0<τ)
    (P : scale)
    (large : bulkGuardCutoff (16*H^2) (2*j) L τ≤v) :
    all^2*L≤v ∧ ∀ a₀ : Nat,a₀≤all^2→(a₀:Rat)/(v:Rat)≤τ := by
  have s := guard_scale_count P
  have z : 8*(H*(v.log2.log2+1)^j)^2 = 8*H^2*(v.log2.log2+1)^(2*j) := by
    rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm j 2,Nat.mul_assoc]
  rw [z] at s
  have sq := Nat.pow_le_pow_left s 2
  have e : (8*H^2*(v.log2.log2+1)^(2*j))*2=16*H^2*(v.log2.log2+1)^(2*j) := by
    rw [Nat.mul_comm _ 2,←Nat.mul_assoc,←Nat.mul_assoc]
  rw [←Nat.pow_mul,e] at sq
  have use := bulk_guard_from_cutoff (16*H^2) (2*j) (L:Rat) τ Rat.natCast_nonneg τ0 v large (all^2) sq
  have vpos := Rat.natCast_pos.mpr v0
  have l1 : 1≤(L:Rat) := Rat.natCast_le_natCast.mpr p
  have m0 := Rat.mul_nonneg (Rat.natCast_nonneg (a:=all^2)) (Rat.natCast_nonneg (a:=L))
  have r0 := Rat.mul_nonneg (Rat.le_of_lt τ0) (Rat.le_of_lt vpos)
  have V : (all^2:Rat)≤(all^2:Rat)*(L:Rat) := by
    have x := Rat.mul_le_mul_of_nonneg_left l1 (Rat.natCast_nonneg (a:=all^2))
    rwa [Rat.mul_one] at x
  have lev := Rat.mul_nonneg m0 (Rat.le_of_lt τ0)
  have cap : (all^2:Rat)*(L:Rat)≤(v:Rat) := by
    apply Rat.le_of_mul_le_mul_right _ τ0
    simp only [Rat.div_def] at use
    grind only
  have num : all^2*L≤v := Rat.natCast_le_natCast.mp (by rwa [Rat.natCast_mul])
  refine ⟨num,?_⟩
  intro a₀ m
  apply Rat.le_of_mul_le_mul_right _ vpos
  rw [Rat.div_mul_cancel (Rat.ne_of_gt vpos)]
  apply Rat.le_trans (Rat.natCast_le_natCast.mpr m)
  simp only [Rat.div_def] at use
  grind only

theorem guard_parts_big :
    1≤all ∧ m+1≤all ∧ shadow≤all ∧ a*D≤all ∧ (D+1)^r+m≤all ∧ guest+m+3≤all ∧
      m*guest+1≤all ∧ guest+m*guest+(D+1)^r+a+1≤all ∧ a≤all := by
  have pos : 0<guest := by unfold skeletonPerGuest;omega
  have h := Nat.le_mul_of_pos_right m pos
  unfold fullGuard
  dsimp
  omega


theorem screen_from_square {s f : Nat} (density : 5≤χ)
    (room : 14*2^(2*χ)≤v) (large : screenFactor χ c 1≤L)
    (pos : 1≤f) (width : s≤f) (q : Q≤f) (mask : m≤f)
    (sq : f^2*L≤v) :
    Screen v s χ ∧ 4*s*Q≤blockSize v χ ∧ 4*2^χ*s*c≤v ∧ s*m≤blockSize v χ := by
  have ok := Nat.le_trans (Nat.mul_le_mul_left (f^2) large) sq
  obtain ⟨scr,ptr,charge,tight⟩ := screen_billed density room ok
  have short : s≤f^2 := by rw [Nat.pow_two];exact Nat.le_trans width (Nat.le_mul_of_pos_right f pos)
  have base : s*Q≤f^2 := by rw [Nat.pow_two];exact Nat.mul_le_mul width q
  refine ⟨⟨density,Nat.le_trans short scr.width,room⟩,?_,?_,?_⟩
  · rw [Nat.mul_assoc]
    rw [Nat.mul_one] at ptr
    exact Nat.le_trans (Nat.mul_le_mul_left _ base) ptr
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ short)) charge
  · exact Nat.le_trans (by rw [Nat.pow_two];exact Nat.mul_le_mul width mask) tight

theorem fixed_screens (v0 : 0<v) (p : 0<L) (τ0 : 0<τ)
    (P : scale) (large : bulkGuardCutoff (16*H^2) (2*j) L τ≤v)
    (density : 5≤χ) (room : 14*2^(2*χ)≤v) (lg : screenFactor χ c 1≤L)
    (q : Q≤guest) :
    Screen v shadow χ ∧ 4*shadow*Q≤blockSize v χ ∧ 4*2^χ*shadow*c≤v ∧
    shadow*m≤blockSize v χ ∧ (D+1)^r*L≤v ∧
    (∀ a₀ : Nat,a₀≤all^2→(a₀:Rat)/(v:Rat)≤τ) := by
  have parts := guard_parts_big (v:=v) (w:=w) (K:=K) (D:=D) (b:=b) (a:=a) (m:=m) (r:=r)
  obtain ⟨sq,k⟩ := guard_square v0 p τ0 P large
  obtain ⟨scr,mesh,charge,s⟩ := screen_from_square density room lg parts.1 parts.2.2.1
    (Q:=Q) (m:=m) (by omega) (by omega) sq
  have floor : all≤all^2 := by rw [Nat.pow_two];exact Nat.le_mul_of_pos_right _ parts.1
  exact ⟨scr,mesh,charge,s,Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) sq,k⟩

end BHPT.AtomPrep.Decomp.Stage
