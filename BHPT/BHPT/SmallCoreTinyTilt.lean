module
public import BHPT.SmallCoreWeightedSelection
public import BHPT.SmallCoreMaskGrowing

@[expose] public section

/-! Exact compensation after the sample. The row certificate is
uniform over every rational tilt, including those chosen from the
actually exposed sample. No independence across the two stages is
assumed. -/
namespace BHPT.SmallCore.BlockEligibility.Weighted
open SafePairs MaskGram MaskCoins

structure Tilt (q : Nat) where
  weight : Fin q→Rat
  band : ∀ x,(98:Rat)/100≤weight x ∧ weight x≤(102:Rat)/100
  total : rowMass (List.finRange q) weight=(q:Rat)

namespace Tilt
variable {b q d : Nat}

theorem positive (V : Tilt q) (x : Fin q) : 0<V.weight x :=
  by
    have h := (V.band x).1
    have g : (0:Rat)<98/100 := by decide +kernel
    grind

def compensated (c : Fin q→Rat) (μ t : Rat) (μ0 : 0<μ)
    (ordinary : (92:Rat)/100*t≤μ)
    (zero : rowMass (List.finRange q) c=0)
    (loads : ∀ x,-((11:Rat)/1000*t)≤c x ∧ c x≤(11:Rat)/1000*t) : Tilt q where
  weight := fun x => 1-c x/μ
  band x := by
    have a := loads x
    have e : (11:Rat)/1000*t≤(2:Rat)/100*μ := by
      have t0 : 0≤t := by grind
      have w := Rat.mul_le_mul_of_nonneg_left ordinary (by decide +kernel : (0:Rat)≤2/100)
      grind
    have cL : -((2:Rat)/100)≤c x/μ := by
      apply Rat.le_of_mul_le_mul_right _ μ0
      rw [Rat.div_mul_cancel (Rat.ne_of_gt μ0)]
      grind
    have cU : c x/μ≤(2:Rat)/100 := by
      apply Rat.le_of_mul_le_mul_right _ μ0
      rw [Rat.div_mul_cancel (Rat.ne_of_gt μ0)]
      grind
    constructor <;> grind
  total := by
    let A := List.finRange q
    have e (x : Fin q) : 1-c x/μ=(1:Rat)+(-μ⁻¹)*c x := by
      rw [Rat.div_def]
      grind
    rw [rowMass_congr A _ _ (fun x _ => e x),rowMass_add,rowMass_scale,
      rowMass_const,List.length_finRange,zero,Rat.one_mul,Rat.mul_zero,Rat.add_zero]

theorem compensated_payment (c : Fin q→Rat) (μ t : Rat) (μ0 : 0<μ)
    (ordinary : (92:Rat)/100*t≤μ)
    (zero : rowMass (List.finRange q) c=0)
    (loads : ∀ x,-((11:Rat)/1000*t)≤c x ∧ c x≤(11:Rat)/1000*t) (x : Fin q) :
    (compensated c μ t μ0 ordinary zero loads).weight x*μ+c x=μ := by
  change (1-c x/μ)*μ+c x=μ
  have h := Rat.div_mul_cancel (a:=c x) (Rat.ne_of_gt μ0)
  grind

def masked (V : Tilt q) (mask : Fin b→Fin q→Bool) (i : Fin b) : Rat :=
  rowMass ((List.finRange q).filter (mask i)) V.weight

def drift (V : Tilt q) (σ : Rat) (mask : Fin b→Fin q→Bool) (i : Fin b) : Rat :=
  V.masked mask i-σ*(q:Rat)

theorem rectangle_eq (V : Tilt q) (σ : Rat) (mask : Fin b→Fin q→Bool) (I : List (Fin b)) :
    weightedRectangle σ mask I V.weight=rowMass I (V.drift σ mask) := by
  unfold weightedRectangle column
  have point (x : Fin q) :
      V.weight x*rowMass I (fun i => centered σ mask i x)=
        rowMass I (fun i => V.weight x*centered σ mask i x) :=
    (rowMass_scale I _ _).symm
  rw [rowMass_congr _ _ _ (fun x _ => point x),rowMass_swap]
  apply rowMass_congr
  intro i im
  let L := List.finRange q
  have mul (x : Fin q) : V.weight x*centered σ mask i x=
      (if mask i x then V.weight x else 0)+(-σ)*V.weight x := by
    unfold centered bit
    split <;> grind
  rw [rowMass_congr L _ _ (fun x _ => mul x),rowMass_add,rowMass_scale,V.total,
    ←rowMass_filter]
  unfold drift masked
  grind

def outliers (V : Tilt q) (σ α : Rat) (mask : Fin b→Fin q→Bool) (sign : Bool) : List (Fin b) :=
  (List.finRange b).filter (fun i => decide (α*(q:Rat)<if sign then -(V.drift σ mask i) else V.drift σ mask i))

theorem not_outlier (V : Tilt q) (σ α : Rat) (mask : Fin b→Fin q→Bool)
    (i : Fin b) (a : i∉V.outliers σ α mask false) (e : i∉V.outliers σ α mask true) :
    -(α*(q:Rat))≤V.drift σ mask i ∧ V.drift σ mask i≤α*(q:Rat) := by
  simp only [outliers,List.mem_filter,List.mem_finRange,true_and,
    Bool.false_eq_true,ite_false,ite_true,decide_eq_true_eq] at a e
  constructor <;> grind

theorem outlier_count (V : Tilt q) (σ α : Rat) (α0 : 0<α) (q0 : 0<q)
    (mask : Fin b→Fin q→Bool)
    (rect : ∀ I : List (Fin b),I.Nodup→
      -(2*α*α*(q:Rat)*(q:Rat))≤weightedRectangle σ mask I V.weight ∧
        weightedRectangle σ mask I V.weight≤2*α*α*(q:Rat)*(q:Rat))
    (sign : Bool) : ((V.outliers σ α mask sign).length:Rat)≤2*α*(q:Rat) := by
  let A := V.outliers σ α mask sign
  have h := rect A ((List.nodup_finRange _).filter _)
  rw [V.rectangle_eq] at h
  have g := rowMass_le A (fun _ => α*(q:Rat))
    (fun i => if sign then -(V.drift σ mask i) else V.drift σ mask i) (fun x xm => by
      have z := (List.mem_filter.mp xm).2
      exact Rat.le_of_lt (of_decide_eq_true z))
  rw [rowMass_const] at g
  have cap := Rat.mul_pos α0 (Rat.natCast_pos.mpr q0)
  apply Rat.le_of_mul_le_mul_left _ cap
  cases s : sign
  · simp only [s,Bool.false_eq_true,ite_false] at g
    grind
  · simp only [s,ite_true] at g
    have e (i : Fin b) : -(V.drift σ mask i)=(-1:Rat)*V.drift σ mask i := by grind
    rw [rowMass_congr A _ _ (fun x _ => e x),rowMass_scale] at g
    grind

theorem actual_outlier_count (V : Tilt q) {W : WeightBook b} {σ α : Rat}
    (mask : Fin b→Fin q→Bool) (M : BasicMasks W σ (slack q d) mask)
    (σ01 : 0≤σ ∧ σ≤1) (α0 : 0<α) (q0 : 0<q) (d0 : 0<d)
    (pool : b≤22*q) (large : (44:Rat)≤(α*α)*(α*α)*(q:Rat))
    (accurate : 2904*((d:Rat)⁻¹)≤(α*α)*(α*α)) (sign : Bool) :
    ((V.outliers σ α mask sign).length:Rat)≤2*α*(q:Rat) := by
  apply V.outlier_count σ α α0 q0 mask _ sign
  intro I id
  have wBound (x : Fin q) : 0≤V.weight x ∧ V.weight x≤2 :=
    ⟨Rat.le_of_lt (V.positive x),Rat.le_trans (V.band x).2 (by decide +kernel)⟩
  have e := M.rectangle σ01 (Rat.mul_nonneg (Rat.le_of_lt α0) (Rat.le_of_lt α0)) d0
    pool large accurate I id V.weight 2 wBound (by decide)
  grind

/-- Passing to one genuine legal subset loses only the number of
excluded physical labels times the maximum tilt. -/
theorem subset_offers {α : Type} [DecidableEq α] (L A : List α) (w : α→Rat) (W : Rat)
    (Ld : L.Nodup) (Ad : A.Nodup) (sub : ∀ x∈A,x∈L)
    (bound : ∀ x∈L,0≤w x ∧ w x≤W) (u : Nat) (loss : L.length≤A.length+u) (W0 : 0≤W) :
    rowMass L w-W*(u:Rat)≤rowMass A w ∧ rowMass A w≤rowMass L w := by
  let yes (x : α) := decide (x∈A)
  let R := L.filter (fun x => !yes x)
  have h : (L.filter yes).Perm A :=
    (List.perm_ext_iff_of_nodup (Ld.filter _) Ad).mpr (by intro x; simp [yes]; exact fun h => sub x h)
  have hLen : L.length=(L.filter yes).length+R.length := by
    have e := rowMass_partition L yes (fun _ => (1:Rat))
    simp only [rowMass_const,Rat.one_mul,←Rat.natCast_add] at e
    exact Rat.natCast_inj.mp e
  have RLen : R.length≤u := by
    rw [h.length_eq] at hLen
    omega
  have e := rowMass_partition L yes w
  rw [rowMass_perm h] at e
  change rowMass L w=rowMass A w+rowMass R w at e
  have low : 0≤rowMass R w := by
    have s := rowMass_le R (fun _ => 0) w (fun x xR => (bound x (List.mem_filter.mp xR).1).1)
    rwa [rowMass_const,Rat.zero_mul] at s
  have upper := rowMass_le R w (fun _ => W) (fun x xR => (bound x (List.mem_filter.mp xR).1).2)
  rw [rowMass_const] at upper
  have H := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr RLen) W0
  grind

theorem legal_row (V : Tilt q) (σ α : Rat) (mask : Fin b→Fin q→Bool)
    (i : Fin b) (A : List (Fin q)) (Ad : A.Nodup) (inside : ∀ x∈A,mask i x=true)
    (u : Nat) (loss : ((List.finRange q).filter (mask i)).length≤A.length+u)
    (small : (2:Rat)*(u:Rat)≤α*(q:Rat))
    (a : i∉V.outliers σ α mask false) (e : i∉V.outliers σ α mask true) :
    σ*(q:Rat)-2*α*(q:Rat)≤rowMass A V.weight ∧
      rowMass A V.weight≤σ*(q:Rat)+2*α*(q:Rat) := by
  have g := V.not_outlier σ α mask i a e
  have d := subset_offers ((List.finRange q).filter (mask i)) A V.weight 2
    ((List.nodup_finRange _).filter _) Ad
    (fun x h => List.mem_filter.mpr ⟨List.mem_finRange _,inside x h⟩)
    (fun x _ => ⟨Rat.le_of_lt (V.positive x),Rat.le_trans (V.band x).2 (by decide +kernel)⟩) u loss (by decide)
  change V.masked mask i-2*(u:Rat)≤rowMass A V.weight ∧ rowMass A V.weight≤V.masked mask i at d
  unfold drift at g
  constructor <;> grind

theorem all_row (V : Tilt q) (σ : Rat) (σ0 : 0≤σ) (A : List (Fin q))
    (size : (99:Rat)/100*σ*(q:Rat)≤A.length) :
    (95:Rat)/100*σ*(q:Rat)≤rowMass A V.weight := by
  have d := rowMass_le A (fun _ => (98:Rat)/100) V.weight (fun x _ => (V.band x).1)
  rw [rowMass_const] at d
  have e := Rat.mul_le_mul_of_nonneg_left size (by decide +kernel : (0:Rat)≤98/100)
  have ax := Rat.mul_nonneg σ0 (Rat.natCast_nonneg (a:=q))
  grind

end Tilt
end BHPT.SmallCore.BlockEligibility.Weighted
