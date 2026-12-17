module
public import BHPT.PhysicalResidualAllowance

@[expose] public section
namespace BHPT.AtomPrep.Decomp.Stage
open SmallMenu FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion
variable {v w K r D b a m L H j χ c Q : Nat} {τ : Rat}
local notation "guest" => skeletonPerGuest v w K
local notation "shadow" => ((D+1)^r+(b+2*(D+1)^r))
local notation "all" => fullGuard v w K D b a m r
local notation "V" => (v:Rat)

open TerminalMoments
/-! All durable parameters of the lower comparison can be chosen
before K. The later lower bounds on v are single finite expressions. -/

def primaryGain (τ : Rat) := natCeil (1/τ)+1
def primaryDepth (c : Nat) := 3+96*c
def primaryBits (τ : Rat) := 5+natCeil (2617/τ)
def primaryWidth (τ : Rat) (c amp : Nat) :=
  max (natCeil (2/τ))
    (max (10*screenFactor (primaryBits τ) c (primaryDepth c)) (3*primaryGain τ*amp))

theorem primary_parameters {amp : Nat} (τ0 : 0<τ) (room : primaryWidth τ c amp≤L) :
    let s := primaryGain τ
    let χ := primaryBits τ
    0<s ∧ 1/(s:Rat)≤τ ∧ 5≤χ ∧ 2617≤τ*((2^χ:Nat):Rat) ∧
    0<L ∧ 2≤τ*(L:Rat) ∧ 10*screenFactor χ c (primaryDepth c)≤L ∧
      screenFactor χ c 1≤L ∧ 3*s*amp≤L := by
  simp only [primaryWidth,Nat.max_le] at room
  have gain := large_charge τ0 (by decide : (0:Rat)<1) (Nat.le_succ (natCeil (1/τ)))
  have g : 1/((primaryGain τ):Rat)≤τ := by
    have h := Rat.natCast_pos.mpr (by unfold primaryGain;omega : 0<primaryGain τ)
    apply Rat.le_of_mul_le_mul_right _ h
    rw [Rat.div_mul_cancel (Rat.ne_of_gt h)]
    exact gain
  have s : 5≤primaryBits τ := by unfold primaryBits;omega
  have high : natCeil (2617/τ)≤2^primaryBits τ :=
    Nat.le_trans (show _≤primaryBits τ by unfold primaryBits;omega) (Nat.le_of_lt Nat.lt_two_pow_self)
  have D : 0<primaryDepth c := by unfold primaryDepth;omega
  have increase : screenFactor (primaryBits τ) c 1≤screenFactor (primaryBits τ) c (primaryDepth c) :=
    Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ D) _) _
  have pos : 0<screenFactor (primaryBits τ) c 1 := by
    have hh : 0<2^(2*primaryBits τ) := Nat.pow_pos (by decide)
    unfold screenFactor
    omega
  exact ⟨Nat.succ_pos _,g,s,large_charge τ0 (by decide) high,by omega,large_charge τ0 (by decide) room.1,
    room.2.1,by omega,room.2.2⟩

theorem primary_dyad {t : Nat} {ζ : Rat} (zs : ζ≤τ)
    (bits : ((48*(D+1)*Q:Nat):Rat)≤ζ*((2^t:Nat):Rat)) :
    (Q:Rat)/((2^t:Nat):Rat)≤τ := by
  have cost : Q≤48*(D+1)*Q := Nat.le_mul_of_pos_left _ (by omega)
  have pos := Rat.natCast_pos.mpr (Nat.pow_pos (a:=2) (n:=t) (by decide))
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  exact Rat.le_trans (Rat.natCast_le_natCast.mpr cost)
    (Rat.le_trans bits (Rat.mul_le_mul_of_nonneg_right zs (Rat.le_of_lt pos)))

def primaryReserveCutoff (K c H j L : Nat) (chart β τ : Rat) :=
  max (natCeil (8/β))
    (max (primaryCutoff K c (primaryGain τ) (primaryDepth c) (primaryBits τ) chart τ)
      (bulkGuardCutoff (16*H^2) (2*j) L τ))

theorem primary_ready {chart β depth ζ : Rat} {amp t : Nat}
    (v0 : 0<v) (τ0 : 0<τ) (room : primaryWidth τ c amp≤L)
    (wide : L≤v) (rich : (8+3*loadMultiple c)*L≤w)
    (div : depth≤(c:Rat)) (q : Q≤guest)
    (bits : ((48*(D+1)*Q:Nat):Rat)≤ζ*((2^t:Nat):Rat))
    (P : GuardScale v w K D b a m r (H*(v.log2.log2+1)^j))
    (big : primaryReserveCutoff K c H j L chart β τ≤v) :
    let s := primaryGain τ
    let χ := primaryBits τ
    let U := primaryDepth c
    PrimaryScale v w K Q D r (U*s+1) s U (longMenu v L) χ L c t chart depth ζ τ ∧
     Screen v shadow χ ∧ 4*shadow*Q≤blockSize v χ ∧ 4*2^χ*shadow*c≤v ∧
      shadow*m≤blockSize v χ ∧
      3*s*amp*((D+1)^r+m)≤v ∧
      (∀ a₀ : Nat,a₀≤all^2→(a₀:Rat)/V≤τ) := by
  obtain ⟨s0,_,den,_,l0,_,width,narrow,rate⟩ := primary_parameters τ0 room
  simp only [primaryReserveCutoff,Nat.max_le] at big
  have pace := big.2.1
  have buy : 14*2^(2*primaryBits τ)≤v := by
    simp only [primaryCutoff,Nat.max_le] at pace
    exact pace.1.1
  obtain ⟨test,paid,billed,tight,ball,slope⟩ := fixed_screens v0 l0 τ0 P big.2.2 den buy narrow q
  have gate : 3+96*depth≤(primaryDepth c:Rat) := by
    simp only [primaryDepth,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
    grind only
  have reach := primary_from_cutoff den gate l0 wide width s0 τ0 rich ball bits pace
  have sq := (guard_square v0 l0 τ0 P big.2.2).1
  have parts := guard_parts_big (v:=v) (w:=w) (K:=K) (D:=D) (b:=b) (a:=a) (m:=m) (r:=r)
  have bound : all≤all^2 := by rw [Nat.pow_two];exact Nat.le_mul_of_pos_right _ parts.1
  refine ⟨reach,test,paid,billed,tight,?_,slope⟩
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul (by omega) rate) sq

end BHPT.AtomPrep.Decomp.Stage
