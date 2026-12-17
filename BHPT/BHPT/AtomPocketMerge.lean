module
public import BHPT.PinMergeScale
public import BHPT.PinRawForecast
public import BHPT.BinaryParameters

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble

structure PocketMerge where
  steps : Nat
  reach : Nat
  keep : Rat
  lo : Rat
  loss : Rat
  steps_pos : 0<steps
  keep_low : 0≤keep
  keep_high : keep≤1
  lo_pos : 0≤lo
  lo_fit : lo≤((1:Rat)/2)*(keep-2*keep^(reach+1))
  loss_pos : 0≤loss
  gain : 1-loss≤((2^steps:Nat):Rat)*lo^steps

/-- An explicit merge schedule with dyadic depth linear in the
log-log parameter, component cutoff quartic in that parameter,
and loss equal to twice the depth coefficient over that parameter. -/
theorem choose_pocket_merge (A b : Nat) (A0 : 0<A) (bA : 2*A≤b) :
    ∃ Z : PocketMerge,Z.steps=A*b ∧ Z.reach=2*b^4 ∧ Z.loss=2*(A:Rat)/(b:Rat) := by
  have b2 : 2≤b := by omega
  have b0 : 0<(b:Rat) := Rat.natCast_pos.mpr (by omega)
  let q := (b:Rat)⁻¹
  let β := q*q
  let ε := 2*β
  let n := A*b
  let d := 2*b^4
  let s := 1-β
  let lo := ((1:Rat)/2)*(s-2*s^(d+1))
  let e := (n:Rat)*ε
  have cq : (b:Rat)*q=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt b0)
  have q0 : 0<q := Rat.inv_pos.mpr b0
  have qH : q≤1/2 := by
    apply Rat.le_of_mul_le_mul_right _ b0
    have p := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr b2)
      (show (0:Rat)≤1/2 by grind)
    simp only [Rat.natCast_ofNat] at p
    have c := Rat.div_mul_cancel (a := 1) (show (2:Rat)≠0 by decide)
    grind
  have β0 : 0<β := Rat.mul_pos q0 q0
  have t := Rat.mul_le_mul_of_nonneg_right qH (Rat.le_of_lt q0)
  have u := Rat.mul_le_mul_of_nonneg_left qH (show (0:Rat)≤1/2 by grind)
  have eps1 : ε≤1 := by dsimp [ε,β]; grind
  have eps0 : 0≤ε := Rat.mul_nonneg (by decide) (Rat.le_of_lt β0)
  have β1 : β≤1 := by dsimp [ε] at eps1; grind
  have level : e=2*(A:Rat)/(b:Rat) := by
    dsimp only [e,n,ε,β]
    rw [Rat.natCast_mul]
    change (A:Rat)*(b:Rat)*(2*(q*q))=2*(A:Rat)*q
    grind
  have tot : e≤1 := by
    have eq := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr bA) (Rat.le_of_lt q0)
    rw [Rat.natCast_mul,Rat.natCast_ofNat,cq] at eq
    exact level.symm ▸ eq
  have tail : 2≤β*(1+((d+1:Nat):Rat)*β) := by
    have dd : (d:Rat)*β*β=2 := by
      dsimp only [d,β]
      rw [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat]
      simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
      grind
    have m := Rat.mul_nonneg (Rat.le_of_lt β0) (Rat.le_of_lt β0)
    rw [Rat.natCast_add,Rat.natCast_ofNat]
    grind
  have dec := geometric_decay_product β (Rat.le_of_lt β0) β1 (d+1)
  have div0 : 0<1+((d+1:Nat):Rat)*β := by
    have q := Rat.mul_nonneg (show (0:Rat)≤((d+1:Nat):Rat) from Rat.natCast_nonneg) (Rat.le_of_lt β0)
    grind
  have tiny : 2*s^(d+1)≤β := by
    apply Rat.le_of_mul_le_mul_right _ div0
    rw [Rat.mul_assoc]
    have p := Rat.mul_le_mul_of_nonneg_left dec (by decide : (0:Rat)≤2)
    rw [Rat.mul_one] at p
    exact Rat.le_trans p tail
  have l0 : 0≤lo := Rat.mul_nonneg (by grind) (by change 0≤1-β-2*s^(d+1); dsimp [ε] at eps1; grind)
  have gain := merge_budget n d β ε β0 β1 eps0 eps1 (Rat.le_refl) tail tot
  have m := Rat.mul_le_mul_of_nonneg_right gain
    (show (0:Rat)≤((2^n:Nat):Rat) from Rat.natCast_nonneg)
  have h : 1-e≤((2^n:Nat):Rat)*lo^n := by
    change ((1:Rat)/2)^n*(1-e)*((2^n:Nat):Rat)≤lo^n*((2^n:Nat):Rat) at m
    have c := half_pow_times_count n
    grind
  exact ⟨⟨n,d,s,lo,e,Nat.mul_pos A0 (by omega),by dsimp [s]; grind,
    by dsimp [s]; grind,l0,Rat.le_refl,Rat.mul_nonneg Rat.natCast_nonneg eps0,h⟩,rfl,rfl,level⟩

def mergeLogDepth (v : Nat) : Nat := v.log2.log2+1

theorem eventual_merge_depth (b : Nat) :
    ∃ v₀ : Nat,∀ v≥v₀,b≤mergeLogDepth v := by
  refine ⟨2^(2^b),?_⟩
  intro v hv
  have p : 0<2^(2^b) := Nat.pow_pos (by decide)
  have v0 : v≠0 := by omega
  have h := (Nat.le_log2 v0).mpr hv
  have z : v.log2≠0 := by have q : 0<2^b := Nat.pow_pos (by decide); omega
  have d := (Nat.le_log2 z).mpr h
  unfold mergeLogDepth
  omega

theorem eventual_pocket_merge (A : Nat) (A0 : 0<A) (ε : Rat) (ε0 : 0<ε) :
    ∃ v₀ : Nat,∀ v≥v₀,∃ Z : PocketMerge,
      Z.steps=A*mergeLogDepth v ∧ Z.reach=2*(mergeLogDepth v)^4 ∧ Z.loss≤ε := by
  let h := 2*(A:Rat)/ε
  let a := TerminalMoments.natCeil h
  have h0 : 0≤h := Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
    (Rat.le_of_lt (Rat.inv_pos.mpr ε0))
  have lo := (TerminalMoments.natCeil_between h h0).1
  obtain ⟨v₀,deep⟩ := eventual_merge_depth (max (2*A) a)
  refine ⟨v₀,?_⟩
  intro v hv
  let b := mergeLogDepth v
  have bb := deep v hv
  have d : 2*A≤b := Nat.le_trans (Nat.le_max_left ..) bb
  have e : a≤b := Nat.le_trans (Nat.le_max_right ..) bb
  obtain ⟨Z,n,r,err⟩ := choose_pocket_merge A b A0 d
  refine ⟨Z,n,r,?_⟩
  rw [err]
  have p : 0<(b:Rat) := Rat.natCast_pos.mpr (by omega)
  have u := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans lo (Rat.natCast_le_natCast.mpr e)) (Rat.le_of_lt ε0)
  change (2*(A:Rat)/ε)*ε≤(b:Rat)*ε at u
  rw [Rat.div_mul_cancel (Rat.ne_of_gt ε0)] at u
  apply Rat.le_of_mul_le_mul_right _ p
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p)]
  grind

end BHPT.AtomPrep.PinMerge
