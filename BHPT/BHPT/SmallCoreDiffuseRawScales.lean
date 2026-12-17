module
public import BHPT.SmallCoreDiffuseTinyReserve

@[expose] public section

/-! Parameter arithmetic for a homogeneous diffuse block. Use the
same scale R in the good-site thresholds, type reserve, and masks. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure SampleFactorial.Tickets
open Weighted Weighted.Hybrid Weighted.Hybrid.TinyTape TinyMeans
open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells MaskGram
open RegularGreedy
variable {F : Family b} {ρ z : Rat} {C : Prepared F (exactMean F) ρ} {T R d : Nat}

def maskDen (R : Nat) : Nat := 2904*R^16

theorem maskDen_valid (big : 1000000≤R) :
    200000≤maskDen R ∧ 2904*((maskDen R:Rat)⁻¹)≤maskCost R*maskCost R := by
  have a : R≤R^16 := by
    simpa using Nat.pow_le_pow_right (show 1≤R by omega) (show 1≤16 by decide)
  refine ⟨by unfold maskDen; omega,?_⟩
  have f : (R:Rat)^16 = ((R:Rat)^4*(R:Rat)^4)*((R:Rat)^4*(R:Rat)^4) := by
    grind
  unfold maskDen maskCost outlierScale
  rw [Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_pow,f]
  simp only [Rat.inv_mul_rev]
  have cancel : (2904:Rat)*(2904:Rat)⁻¹=1 := Rat.mul_inv_cancel _ (by decide +kernel)
  rw [Rat.mul_comm _ ((2904:Rat)⁻¹),←Rat.mul_assoc,cancel,Rat.one_mul]
  exact Rat.le_refl

theorem mask_room {q : Nat} (T0 : 0<T) (big : 1000000≤R) (micro : 1000*R^100*T≤q) :
    (44:Rat)≤maskCost R*maskCost R*(q:Rat) := by
  have fit : 44*R^16≤q := by
    have h := Nat.pow_le_pow_right (show 1≤R by omega) (show 16≤100 by decide)
    have mult := Nat.le_mul_of_pos_right (1000*R^100) T0
    omega
  have via := Rat.natCast_le_natCast.mpr fit
  push_cast at via
  have f : (R:Rat)^16 = ((R:Rat)^4*(R:Rat)^4)*((R:Rat)^4*(R:Rat)^4) := by
    grind
  have pos : 0<(R:Rat)^16 := by
    rw [←Rat.natCast_pow]
    exact Rat.natCast_pos.mpr (Nat.pow_pos (by omega))
  have e := Rat.mul_le_mul_of_nonneg_right via (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  rw [Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt pos),Rat.mul_one,Rat.mul_comm,f] at e
  simpa only [maskCost,outlierScale,Rat.inv_mul_rev] using e

theorem quadratic_order (n b : Nat) (n4 : 4≤n) (small : b≤n) :
    (4:Rat)*((b+b+b*b:Nat):Rat)+1≤(2:Rat)^Nibble.dyadicOrder n 4 := by
  let m := 2^(n.log2+1)
  have mn : n<m := Nat.lt_log2_self
  have mm : m≤m*m := Nat.le_mul_of_pos_left _ (by omega)
  have bb := Nat.mul_le_mul (show b≤m by omega) (show b≤m by omega)
  have c : 4*(b+b+b*b)+1≤13*(m*m) := by omega
  have h : 13≤m^5 := Nat.le_trans (by decide : 13≤3^5) (Nat.pow_le_pow_left (by omega) _)
  have cmp := Nat.le_trans c (Nat.mul_le_mul_right (m*m) h)
  have e : 4*(b+b+b*b)+1≤2^Nibble.dyadicOrder n 4 := by
    rw [←Nat.pow_two m,←Nat.pow_add] at cmp
    unfold Nibble.dyadicOrder
    change _≤2^(7*(n.log2+1))
    rw [Nat.mul_comm 7, Nat.pow_mul]
    exact cmp
  have ans := Rat.natCast_le_natCast.mpr e
  push_cast at ans ⊢
  exact ans

/-- The large-order requirement is independent of the current family
and of the linear core bound T. -/
def diffuseOrder (Q R : Nat) : Nat :=
  max (originalGrowingOrder (22*maskDen R) Q) (tinyCutoff 4 (precision R))

structure BlockParameters (b n Q T R : Nat) (δ : Rat) : Prop where
  big : 1000000≤R
  groups : R≤Q
  shape : b=evenBlock Q n
  large : diffuseOrder Q R≤n
  positive : 0<T
  fit : 22000*R^100*T≤b
  scale : 300000*precision R≤δ
  budget : 125*δ≤sampleAlpha

namespace BlockParameters
variable {n Q : Nat} {δ : Rat} (p : BlockParameters b n Q T R δ)
include p

theorem bounds : T≤b ∧ ownerCutoff≤b ∧ R≤b ∧ b≤n ∧ 4≤n := by
  have big := p.big
  have T0 := p.positive
  have cap := p.fit
  have p1 := Nat.pow_le_pow_right (show 1≤R by omega) (show 1≤100 by decide)
  rw [Nat.pow_one] at p1
  have p3 := Nat.pow_le_pow_right (show 1≤R by omega) (show 3≤100 by decide)
  have a := Nat.pow_le_pow_left big 3
  have m := Nat.le_mul_of_pos_right (22000*R^100) T0
  have pt := Nat.le_mul_of_pos_left T (show 0<22000*R^100 by omega)
  have m0 := p.groups
  have bq : Q*b≤n := p.shape.symm ▸ evenBlock_mul_le Q n
  have b1 := Nat.le_mul_of_pos_left b (show 0<Q by omega)
  unfold ownerCutoff
  omega

theorem small : precision R≤sampleAlpha/1000000 := by
  have a := p.scale
  have c := p.budget
  unfold sampleAlpha at *
  grind

theorem many : 1≤(b:Rat)*precision R := by
  have q := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr p.bounds.2.2.1)
      (Rat.le_of_lt (precision_pos p.big))
  unfold precision at *
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr
    (show 0<R by have a:=p.big;omega)))] at q
  exact q

theorem short : (b:Rat)≤precision R*(n:Rat) := by
  have pos := precision_pos p.big
  have ub : R*b≤n := Nat.le_trans (Nat.mul_le_mul_right _ p.groups)
    (by rw [p.shape]; exact evenBlock_mul_le Q n)
  have h := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr ub) (Rat.le_of_lt pos)
  unfold precision at *
  rw [Rat.natCast_mul,←Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt
    (Rat.natCast_pos.mpr (show 0<R by have a:=p.big;omega))),Rat.one_mul] at h
  exact h

theorem micro (j : Fin 21) : 1000*R^100*T≤cellSize b j := by
  have fit := p.fit
  have bl := p.bounds.2.1
  unfold ownerCutoff at bl
  have bd := cell_balanced b (by omega) j
  rw [Nat.mul_assoc] at fit ⊢
  omega

theorem numerics (E : Prepared F (exactMean F) (precision R))
    (tiny : (E.threshold:Rat)/exactMean F≤1/(n.log2:Rat)^3) :
    TinyNumerics E T R (maskDen R) (precision R) n Q 0 n 4 := by
  have temp := p.groups
  have g := p.big
  obtain ⟨d0,eps⟩ := maskDen_valid g
  obtain ⟨_,_,_,bn,n4⟩ := p.bounds
  have shape : b=2*(n/(2*Q)) := p.shape
  have o := p.large
  unfold diffuseOrder at o
  exact ⟨by omega,d0,Nat.le_trans (Nat.le_max_left _ _) o,by omega,by omega,
    fun j => mask_room p.positive g (p.micro j),eps,p.micro,precision_pos g,
    Rat.le_trans p.small (by decide +kernel),Nat.le_trans (Nat.le_max_right _ _) o,tiny,
    quadratic_order n b n4 bn⟩
end BlockParameters

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
