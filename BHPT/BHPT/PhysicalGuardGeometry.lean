module
public import BHPT.PhysicalLoadGeometry

@[expose] public section

/-! The finite guard debit is sublinear at the same predeclared
polylog scale, including the complete static guest ball. -/
namespace BHPT.AtomPrep.Decomp.Stage
open PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition Binary

variable {v w K r D b a m f L z u : Nat}

/-- Explicit growth envelope for the raw degree, mask, and hub
counts. They are logarithmic-power scale before taking radius powers. -/
structure GuardScale (v w K D b a m r z : Nat) : Prop where
  pos : 0<z
  degree : D+1≤2^z
  mask : b≤2^z
  rare : a≤2^z
  column : m≤2^z
  hub : skeletonPerGuest v w K+7≤2^z
  rad : r≤z

def fullGuard (v w K D b a m r : Nat) :=
  let g := skeletonPerGuest v w K
  (g+(D+1)^r+3*(m*g+1)) + railFence v w K D r +
    (g+m*g+(D+1)^r+a+1+3*((D+1)^r+(b+2*(D+1)^r))+a) + a*D

theorem guard_scale_count (P : GuardScale v w K D b a m r z) :
    fullGuard v w K D b a m r≤2^(8*z^2) := by
  let g := skeletonPerGuest v w K
  let B := (2:Nat)^z
  have z0 := P.pos
  have one : 0<B := Nat.pow_pos (by decide)
  have two : 2≤B := by simpa [B] using Nat.pow_le_pow_right (n:=2) (by decide) z0
  have x : g+7≤B := P.hub
  have gg : g≤B := by omega
  have hh : D+1≤B := P.degree
  have mg : m*g≤B^2 := by rw [Nat.pow_two];exact Nat.mul_le_mul P.column gg
  have ad : a*D≤B^2 := by rw [Nat.pow_two];exact Nat.mul_le_mul P.rare (by omega)
  have old : (D+1)^r≤B^z := Nat.le_trans (Nat.pow_le_pow_left hh r) (Nat.pow_le_pow_right one P.rad)
  have rr : (g+7)*(D+1)^r≤B^(z+1) := by
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul x old
  let M := B^(z+1)
  have m1 : 1≤M := Nat.one_le_pow _ _ one
  have mb : B≤M := by simpa using Nat.pow_le_pow_right one (show 1≤z+1 by omega)
  have m2 : B^2≤M := Nat.pow_le_pow_right one (by omega)
  have mm : B^z≤M := Nat.pow_le_pow_right one (by omega)
  have aa : a≤B := P.rare
  have bb : b≤B := P.mask
  have q : fullGuard v w K D b a m r≤32*M := by
    change g+(D+1)^r+3*(m*g+1)+(g+7)*(D+1)^r+
      (g+m*g+(D+1)^r+a+1+3*((D+1)^r+(b+2*(D+1)^r))+a)+a*D≤32*M
    omega
  have p : 32≤B^5 := Nat.le_trans (by decide : 32≤2^5) (Nat.pow_le_pow_left two 5)
  have endp := Nat.le_trans q (Nat.mul_le_mul_right M p)
  change _≤B^5*B^(z+1) at endp
  rw [←Nat.pow_add] at endp
  change _≤(2^z)^(5+(z+1)) at endp
  rw [←Nat.pow_mul] at endp
  apply Nat.le_trans endp
  apply Nat.pow_le_pow_right (by decide)
  have t := Nat.mul_le_mul_left z (show 5+(z+1)≤8*z by omega)
  simpa only [Nat.pow_two,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using t

variable {H j : Nat} {τ : Rat}
local notation "guest" => skeletonPerGuest v w K
local notation "old" => (m*guest)
local notation "shadow" => ((D+1)^r+(b+2*(D+1)^r))
local notation "all" => fullGuard v w K D b a m r
local notation "envelope" => (2^((8*H^2)*(v.log2.log2+1)^(2*j)):Nat)
local notation "scale" => GuardScale v w K D b a m r (H*(v.log2.log2+1)^j)

theorem sublinear_guard (v0 : 0<v) (p : 0<L) (τ0 : 0<τ)
    (P : scale)
    (large : bulkGuardCutoff (8*H^2) (2*j) L τ≤v) :
    all≤envelope ∧ railFence v w K D r*L≤v ∧
    ∀ a₀ : Nat,a₀≤all→(a₀:Rat)/(v:Rat)≤τ := by
  have s := guard_scale_count P
  have z : 8*(H*(v.log2.log2+1)^j)^2 = 8*H^2*(v.log2.log2+1)^(2*j) := by
    rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm j 2,Nat.mul_assoc]
  rw [z] at s
  have use := bulk_guard_from_cutoff (8*H^2) (2*j) (L:Rat) τ Rat.natCast_nonneg τ0 v large all s
  have vpos := Rat.natCast_pos.mpr v0
  have l1 : 1≤(L:Rat) := Rat.natCast_le_natCast.mpr p
  have m0 := Rat.mul_nonneg (Rat.natCast_nonneg (a:=all)) (Rat.natCast_nonneg (a:=L))
  have r0 := Rat.mul_nonneg (Rat.le_of_lt τ0) (Rat.le_of_lt vpos)
  have V : (all:Rat)≤(all:Rat)*(L:Rat) := by
    have x := Rat.mul_le_mul_of_nonneg_left l1 (Rat.natCast_nonneg (a:=all))
    rwa [Rat.mul_one] at x
  have lev := Rat.mul_nonneg m0 (Rat.le_of_lt τ0)
  have cap : (all:Rat)*(L:Rat)≤(v:Rat) := by
    apply Rat.le_of_mul_le_mul_right _ τ0
    simp only [Rat.div_def] at use
    grind only
  have num : all*L≤v := Rat.natCast_le_natCast.mp (by rwa [Rat.natCast_mul])
  have low : railFence v w K D r≤all := by unfold fullGuard; dsimp; omega
  refine ⟨s,Nat.le_trans (Nat.mul_le_mul_right L low) num,?_⟩
  intro a₀ m
  apply Rat.le_of_mul_le_mul_right _ vpos
  rw [Rat.div_mul_cancel (Rat.ne_of_gt vpos)]
  apply Rat.le_trans (Rat.natCast_le_natCast.mpr m)
  simp only [Rat.div_def] at use
  grind only

theorem paid_guard_parts (v0 : 0<v) (p : 0<L) (τ0 : 0<τ)
    (P : scale) (large : bulkGuardCutoff (8*H^2) (2*j) L τ≤v) :
    railFence v w K D r*L≤v ∧
    ((guest+(D+1)^r+3*(old+1):Nat):Rat)/(v:Rat)≤τ ∧
    ((3*shadow:Nat):Rat)/(v:Rat)≤τ ∧
    ((old+1:Nat):Rat)/(v:Rat)≤τ ∧
    ((a*D:Nat):Rat)/(v:Rat)≤τ ∧
    1/(v:Rat)≤τ ∧
    ∀ a₀≤a,
      ((guest+old+(D+1)^r+a₀+1:Nat):Rat)/(v:Rat)≤τ ∧
      guest+old+(D+1)^r+a₀+1+3*shadow+a≤envelope := by
  obtain ⟨cnt,fence,q⟩ := sublinear_guard v0 p τ0 P large
  refine ⟨fence,q _ ?_,q _ ?_,q _ ?_,q _ ?_,?_,fun a₀ h=>⟨q _ ?_,Nat.le_trans ?_ cnt⟩⟩
  · unfold fullGuard;dsimp;omega
  · unfold fullGuard;dsimp;omega
  · unfold fullGuard;dsimp;omega
  · unfold fullGuard;dsimp;omega
  · have u := q 1 (by unfold fullGuard;dsimp;omega)
    simpa using u
  · unfold fullGuard;dsimp;omega
  · unfold fullGuard;dsimp;omega

variable {g c : Nat} {Hubs : List (HubPlacement v g)}
    {B : BulkPaint v g c} {offer : BulkHubOffer B Hubs}
    {α ρ F δ e bill : Rat}

theorem paid_pin_toll (v0 : 0<v) (p : 0<L) (τ0 : 0<τ)
    (P : scale) (large : bulkGuardCutoff (8*H^2) (2*j) L τ≤v)
    (M : BulkSelection offer) (rad : M.radius=r) (ex : M.Z.length≤a)
    (α0 : 0≤α) (ρ0 : 0<ρ) (F0 : 0≤F) (bill0 : 0<bill) (bill1 : bill≤1)
    (cut : PinToll.tollCutoff (8*H^2) (2*j) α ρ F bill≤v)
    (δs : δ≤PinToll.precision α ρ (B.bank.scale*offer.upper) bill)
    (es : e≤PinToll.precision α ρ (B.bank.scale*offer.upper) bill)
    (round : (u:Rat)/((2^B.rounds:Nat):Rat)≤PinToll.precision α ρ (B.bank.scale*offer.upper) bill)
    (inflate : M.ζ*(α^3*ρ⁻¹*F)≤bill/4) :
    PinFill.base v a F≤1/4 ∧
    M.limit u (M.guardCap D old guest) (3*shadow) α ρ F e δ (PinFill.cost v a F)≤bill := by
  have pack := (paid_guard_parts v0 p τ0 P large).2.2.2.2.2.2 _ ex
  have bound : M.guardCap D old guest + 3*shadow + a ≤ envelope := by
    rw [BulkSelection.guardCap,rad]
    exact pack.2
  exact PinToll.total_within_cutoff (8*H^2) (2*j) v B.rounds u (M.guardCap D old guest)
    (3*shadow) a v0 α0 ρ0 F0 (Rat.mul_nonneg B.bank.scale_nonneg offer.upper0)
    bill0 bill1 bound cut δs es round inflate

end BHPT.AtomPrep.Decomp.Stage
