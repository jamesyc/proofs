module
public import BHPT.SmallCoreInternalMoments

@[expose] public section

/-! Non-tiny ordinary sites: a checked original mask intersection
bounds the number of exceptional outgoing arcs of a physical tail.
The rank is an explicitly computed natural and fits the same growing
mask construction even after the cubic tiny-mode split. -/
namespace BHPT.SmallCore.BlockEligibility.Internal.Moments
open SafePairs MaskCoins MaskCoins.Wide
open Weighted.Hybrid.TinyTape (reciprocal_anti)

def invCeil (τ : Rat) : Nat := τ⁻¹.ceil.toNat

def rank (τ : Rat) : Nat := (invCeil τ).log2+1

theorem invCeil_cast (τ : Rat) (τ0 : 0<τ) : (invCeil τ:Rat)=(τ⁻¹.ceil:Rat) := by
  have q := Rat.inv_pos.mpr τ0
  have z : (0:Int)≤τ⁻¹.ceil := Rat.intCast_nonneg.mp (Rat.le_trans (Rat.le_of_lt q) Rat.le_ceil)
  change (τ⁻¹.ceil.toNat:Rat)=(τ⁻¹.ceil:Rat)
  rw [←Rat.intCast_natCast,Int.toNat_of_nonneg z]

theorem invCeil_band (τ : Rat) (τ0 : 0<τ) :
    τ⁻¹≤(invCeil τ:Rat) ∧ (invCeil τ:Rat)<τ⁻¹+1 := by
  rw [invCeil_cast τ τ0]
  exact ⟨Rat.le_ceil,Rat.ceil_lt⟩

theorem exp_middle (a : Nat) (a9 : 9≤a) : 20*(a+1)+1≤2^a := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases start : a+1=9
    · change 20*(a+1+1)+1≤2^(a+1)
      rw [start]
      decide
    · have p := ih (by omega)
      rw [Nat.pow_succ]
      omega

theorem rank_budget (τ : Rat) (τ0 : 0<τ) (τSmall : τ≤(1:Rat)/1000) :
    (rank τ:Rat)*τ≤(1:Rat)/20 := by
  let M := invCeil τ
  let a := M.log2
  have guard : 1000≤M := by
    apply Rat.natCast_le_natCast.mp
    have h := reciprocal_anti _ _ τ0 τSmall
    have cap : ((1000:Nat):Rat)≤τ⁻¹ := by
      have e : (((1:Rat)/1000)⁻¹)=(1000:Rat) := by decide +kernel
      rwa [e] at h
    exact Rat.le_trans cap (invCeil_band τ τ0).1
  have m0 : M≠0 := by omega
  have a9 : 9≤a := (Nat.le_log2 m0).mpr (Nat.le_trans (by decide : 2^9≤1000) guard)
  have z := Nat.le_trans (exp_middle a a9) (Nat.log2_self_le m0)
  have g := Rat.natCast_le_natCast.mpr z
  push_cast at g
  have up := (invCeil_band τ τ0).2
  change (M:Rat)<τ⁻¹+1 at up
  have h : 20*((a:Rat)+1)≤τ⁻¹ := by grind
  have e := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt τ0)
  rw [Rat.inv_mul_cancel τ (Rat.ne_of_gt τ0)] at e
  unfold rank
  change ((a+1:Nat):Rat)*τ≤(1:Rat)/20
  push_cast
  grind

theorem rank_grows (N : Nat) (N2 : 2≤N) (τ : Rat) (_τ0 : 0<τ)
    (outsideTiny : (1:Rat)/(N.log2:Rat)^3≤τ) :
    rank τ≤8*(N.log2.log2+2) := by
  let c := N.log2
  have c0 : 0<c := by
    have h : 1≤N.log2 := (Nat.le_log2 (by omega : N≠0)).mpr (by exact N2)
    omega
  have power0 : (0:Rat)<(c:Rat)^3 := Rat.pow_pos (Rat.natCast_pos.mpr c0)
  have h := reciprocal_anti _ _ (Rat.inv_pos.mpr power0) (by simpa only [Rat.div_def,Rat.one_mul,c] using outsideTiny)
  rw [Rat.inv_inv] at h
  have round : τ⁻¹.ceil≤((c^3:Nat):Int) := Rat.ceil_le_iff.mpr (by
    push_cast
    exact h)
  have rounding : invCeil τ≤c^3 := by
    unfold invCeil
    omega
  have lt : c<2^(c.log2+1) := Nat.lt_log2_self
  have pow := Nat.pow_le_pow_left (Nat.le_of_lt lt) 3
  rw [←Nat.pow_mul] at pow
  have M := logarithm_mono (Nat.le_trans rounding pow)
  rw [Nat.log2_two_pow] at M
  unfold rank
  change (invCeil τ).log2+1≤8*(c.log2+2)
  omega

theorem pow_compose (a b c d : Rat) (e : a*b=c*d) (k : Nat) :
    a^k*b^k=c^k*d^k := by
  induction k with
  | zero => simp only [Rat.pow_zero]
  | succ k ih =>
    simp only [Rat.pow_succ]
    grind

theorem pow_order (a b : Rat) (a0 : 0≤a) (h : a≤b) (k : Nat) : a^k≤b^k := by
  have b0 := Rat.le_trans a0 h
  induction k with
  | zero => simp [Rat.pow_zero]
  | succ k ih =>
    simp only [Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih a0)
      (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg b0))

theorem rank_suppression (τ : Rat) (τ0 : 0<τ) : (22*sigma)^rank τ≤τ := by
  let k := rank τ
  have p : invCeil τ<2^k := Nat.lt_log2_self
  have q := Rat.natCast_lt_natCast.mpr p
  push_cast at q
  have u := Rat.le_trans (invCeil_band τ τ0).1 (Rat.le_of_lt q)
  have n : (0:Rat)<(2:Rat)^k := Rat.pow_pos (by decide)
  have r := pow_compose ((1:Rat)/2) 2 1 1 (by decide +kernel) k
  have one : ∀ n : Nat,(1:Rat)^n=1 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [Rat.pow_succ,ih,Rat.one_mul]
  simp only [one,Rat.one_mul] at r
  have e := Rat.mul_le_mul_of_nonneg_right u (Rat.le_of_lt τ0)
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt τ0),Rat.mul_comm] at e
  have half : ((1:Rat)/2)^k≤τ := by
    apply Rat.le_of_mul_le_mul_right _ n
    rw [r]
    exact e
  have scale : (22*sigma)^k≤((1:Rat)/2)^k :=
    pow_order _ _ (by decide +kernel) (by decide +kernel) k
  exact Rat.le_trans scale half

def exceptional (L : List (Fin m)) (mask : Fin m→Fin b→Bool) (w : Fin m→Rat) : List (Fin b) :=
  (List.finRange b).filter (fun x =>
    decide ((1:Rat)/10≤rowMass (L.filter (fun i => mask i x)) w))

theorem exceptional_outgoing (L : List (Fin m)) (nd : L.Nodup) (mask : Fin m→Fin b→Bool)
    (w : Fin m→Rat) (τ : Rat) (τ0 : 0<τ) (τSmall : τ≤(1:Rat)/1000)
    (bounds : ∀ i∈L,0≤w i ∧ w i≤τ) (sum : rowMass L w≤(11:Rat)/10)
    (inter : ∀ D : List (Fin m),D.Nodup→D.length=rank τ→commonCount D mask≤2*(b:Rat)*sigma^rank τ) :
    ((exceptional L mask w).length:Rat)≤2*(b:Rat)*τ := by
  let Y := exceptional L mask w
  let k := rank τ
  have pop : ∀ D : List (Fin m),D.Nodup→D.length=k→D⊆L→
      ((Y.filter (fun y => D.all (fun a => mask a y))).length:Rat)≤2*(b:Rat)*sigma^k := by
    intro D dd len _
    have h := inter D dd len
    have l : (Y.filter (fun y => D.all (fun a => mask a y))).length≤
        ((List.finRange b).filter (fun y => D.all (fun a => mask a y))).length := by
      have nd : Y.Nodup := (List.nodup_finRange _).filter _
      have nd2 : (Y.filter (fun y => D.all (fun a => mask a y))).Nodup := nd.filter _
      apply nd2.length_le_of_subset
      intro x xm
      exact List.mem_filter.mpr ⟨List.mem_finRange _,(List.mem_filter.mp xm).2⟩
    have s := Rat.natCast_le_natCast.mpr l
    unfold commonCount at h
    have e : rowMass (List.finRange b) (fun y => Coins.indicator (D.all (fun a => mask a y)))=
        (((List.finRange b).filter (fun y => D.all (fun a => mask a y))).length:Rat) := by
      unfold Coins.indicator
      rw [←rowMass_filter,rowMass_const,Rat.one_mul]
    rw [e] at h
    exact Rat.le_trans s h
  have upper := sum_over_tips L Y w k mask (2*(b:Rat)*sigma^k) (fun x h => (bounds x h).1) pop
  have lower (x : Fin b) (xm : x∈Y) : ((1:Rat)/20)^k≤moment (L.filter (fun i => mask i x)) w k := by
    have large : (1:Rat)/10≤rowMass (L.filter (fun i => mask i x)) w :=
      of_decide_eq_true (List.mem_filter.mp xm).2
    have cost := rank_budget τ τ0 τSmall
    apply moment_lower _ (nd.filter _) w τ (1/20) (Rat.le_of_lt τ0) (by decide +kernel)
      (fun x h => bounds x (List.mem_filter.mp h).1)
    change (1:Rat)/20+(k:Rat)*τ≤_
    change (k:Rat)*τ≤_ at cost
    grind
  have sumLow := rowMass_le Y (fun _ => ((1:Rat)/20)^k)
    (fun x => moment (L.filter (fun i => mask i x)) w k) lower
  rw [rowMass_const] at sumLow
  have all := moment_upper L nd w (fun x t => (bounds x t).1) (11/10) (by decide +kernel) sum k
  have pre := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) (Rat.natCast_nonneg (a:=b)))
    (Rat.pow_nonneg sigma_unit.1 (n:=k))
  have up := Rat.mul_le_mul_of_nonneg_left all pre
  have t := Rat.le_trans sumLow (Rat.le_trans upper up)
  have e := pow_compose sigma (11/10) (22*sigma) (1/20) (by unfold sigma; decide +kernel) k
  have base := Rat.pow_pos (by decide +kernel : (0:Rat)<1/20) (n:=k)
  have m : (22*sigma)^k≤τ := rank_suppression τ τ0
  have bound := Rat.mul_le_mul_of_nonneg_left m (Rat.mul_nonneg (by decide : (0:Rat)≤2) (Rat.natCast_nonneg (a:=b)))
  change ((Y.length:Rat))≤2*(b:Rat)*τ
  apply Rat.le_of_mul_le_mul_left _ base
  calc
    _≤2*(b:Rat)*sigma^k*((11:Rat)/10)^k := t
    _=2*(b:Rat)*(sigma^k*((11:Rat)/10)^k) := by rw [Rat.mul_assoc (2*(b:Rat))]
    _=2*(b:Rat)*((22*sigma)^k*((1:Rat)/20)^k) := congrArg _ e
    _=((1:Rat)/20)^k*(2*(b:Rat)*(22*sigma)^k) := by grind
    _≤_ := Rat.mul_le_mul_of_nonneg_left bound (Rat.le_of_lt base)

theorem exceptional_has_supply (L : List (Fin m)) (nd : L.Nodup) (mask : Fin m→Fin b→Bool)
    (w : Fin m→Rat) (τ t : Rat) (τ0 : 0<τ) (τSmall : τ≤(1:Rat)/1000)
    (small : 2*(b:Rat)≤t)
    (bounds : ∀ i∈L,0≤w i ∧ w i≤τ) (sum : rowMass L w≤(11:Rat)/10)
    (inter : ∀ D : List (Fin m),D.Nodup→D.length=rank τ→commonCount D mask≤2*(b:Rat)*sigma^rank τ) :
    ((exceptional L mask w).length:Rat)≤τ*t := by
  have g := exceptional_outgoing L nd mask w τ τ0 τSmall bounds sum inter
  have h := Rat.mul_le_mul_of_nonneg_left small (Rat.le_of_lt τ0)
  grind

end BHPT.SmallCore.BlockEligibility.Internal.Moments
