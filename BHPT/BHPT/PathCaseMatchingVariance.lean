module
public import BHPT.PathCaseMatchingMean

@[expose] public section

/-! A finite one-test second-moment bound for the actual permutation.
This does not pay the union bound for the paper's polynomial catalogue. -/
namespace BHPT.PathCase.Relabel
open AtomPrep.PinSample Coins Nibble BHPT.SmallCore
variable {α : Type} [DecidableEq α]

def uniformVar (A : List α) (n : Nat) (f : List α → Rat) : Rat :=
  takeMean A n (fun W => (f W - takeMean A n f)^2)

private theorem close_square {x y d : Rat} (bound : Close x y d) :
    (x-y)^2 ≤ d^2 := by
  have l : 0≤d-(x-y) := by have h := bound.1; grind only
  have r : 0≤d+(x-y) := by have h := bound.2; grind only
  have p := Rat.mul_nonneg l r
  rw [Rat.pow_succ,Rat.pow_one,Rat.pow_succ,Rat.pow_one]
  grind only

private theorem variance_shift (A : List α) (n : Nat) (f : List α→Rat) (c : Rat) :
    takeMean A n (fun W => (f W-c)^2) =
      uniformVar A n f+(takeMean A n f-c)^2 := by
  let μ := takeMean A n f
  have e : (fun W => (f W-c)^2) =
      fun W => (f W-μ)^2+(2*(μ-c)*(f W-μ)+(μ-c)^2) := by
    funext W
    simp only [Rat.pow_succ]
    grind only
  have w : (fun W => f W-μ) = fun W => f W + -μ := funext fun _ => Rat.sub_eq_add_neg ..
  rw [e,uniform_add,uniform_add,uniform_scale,w,uniform_add,uniform_const,uniform_const]
  change _ = uniformVar A n f+(μ-c)^2
  have z : μ + -μ = 0 := by grind only
  rw [z,Rat.mul_zero,Rat.zero_add]
  rfl

theorem child_width {A : List α} {n : Nat} {f : List α→Rat} {d : Rat}
    (nd : A.Nodup) (w : Width A (n+1) f d) {x : α} (hx : x∈A) :
    Width (A.erase x) n (fun W => f (x::W)) d := by
  intro W len wn sub u hu v hv
  have xu : x≠u := fun h => nd.not_mem_erase (h.symm ▸ hu)
  have xv : x≠v := fun h => nd.not_mem_erase (h.symm ▸ hv)
  have e := w (x::W) (by simp [len]) (List.nodup_cons.mpr ⟨fun h => nd.not_mem_erase (sub h),wn⟩)
    (fun y hy => (List.mem_cons.mp hy).elim (fun h => h.symm ▸ hx)
      (fun h => List.mem_of_mem_erase (sub h))) u (List.mem_of_mem_erase hu)
      v (List.mem_of_mem_erase hv)
  simpa only [List.map_cons,exchange_fixed xu xv] using e

theorem branches_close {A : List α} {n : Nat} {f : List α→Rat} {d : Rat}
    (nd : A.Nodup) (fit : n+1≤A.length) (w : Width A (n+1) f d) {x : α} (hx : x∈A) :
    Close (nextMean A [] n f x) (takeMean A (n+1) f) d := by
  have nilA := List.ne_nil_of_mem hx
  have z : 0<(A.length:Rat) := Rat.natCast_pos.mpr (by omega)
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr z)
  let M := takeMean A (n+1) f
  let μ := nextMean A [] n f x
  let g := nextMean A [] n f
  have gm : M=(A.length:Rat)⁻¹*(A.map g).sum := prefix_round A n f nilA
  have c (k : Rat) : (A.length:Rat)⁻¹*(A.map fun _ => k).sum=k := by
    rw [rat_sum_const,←Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt z),Rat.one_mul]
  have h (y : α) (hy : y∈A) : Close μ (g y) d :=
    next_width [] A A n f d (by simp) nd (by simp) (fun _ h => h) (by simp)
      fit (by simpa only [List.length_nil,Nat.zero_add] using w) hx hy
  have upper := Rat.mul_le_mul_of_nonneg_left (rat_sum_map_le A _ _ (fun y hy => (h y hy).1)) inv
  have lower := Rat.mul_le_mul_of_nonneg_left (rat_sum_map_le A _ _ (fun y hy => (h y hy).2)) inv
  change (A.length:Rat)⁻¹*(A.map fun _ => μ).sum ≤
      (A.length:Rat)⁻¹*(A.map fun y => g y+d).sum at upper
  change (A.length:Rat)⁻¹*(A.map g).sum ≤
      (A.length:Rat)⁻¹*(A.map fun _ => μ+d).sum at lower
  rw [c,rat_sum_map_add,Rat.mul_add,c,←gm] at upper
  rw [c,←gm] at lower
  exact ⟨upper,lower⟩

/-- Doob second-moment budget on actual without-replacement draws. -/
theorem uniform_variance_bound (A : List α) (n : Nat) (f : List α→Rat) (d : Rat)
    (nd : A.Nodup) (fit : n≤A.length) (w : Width A n f d) :
    uniformVar A n f ≤ (n:Rat)*d^2 := by
  induction n generalizing A f with
  | zero => simp [uniformVar,takeMean,Rat.sub_self,Rat.pow_succ]
  | succ n ih =>
    have a : 0<A.length := by omega
    have z : 0<(A.length:Rat) := Rat.natCast_pos.mpr a
    let μ := takeMean A (n+1) f
    unfold uniformVar
    rw [prefix_round _ _ _ (List.ne_nil_of_length_pos a)]
    have h (x : α) (hx : x∈A) :
        takeMean (A.erase x) n (fun W => (f (x::W)-μ)^2) ≤ (n:Rat)*d^2 + d^2 := by
      rw [variance_shift]
      apply rat_add_le
      · exact ih (A.erase x) (fun W => f (x::W)) (nd.erase _) (by rw [List.length_erase_of_mem hx]; omega)
          (child_width nd w hx)
      · exact close_square (branches_close nd fit w hx)
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (rat_sum_map_le A _ _ h)
      (Rat.le_of_lt (Rat.inv_pos.mpr z)))
    rw [rat_sum_const,←Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt z),Rat.one_mul,Rat.natCast_add,Rat.natCast_ofNat]
    grind only

/-- Exact rational Chebyshev on the same permutation law. -/
theorem uniform_failure (A : List α) (n : Nat) (f : List α→Rat) (d : Rat)
    (nd : A.Nodup) (fit : n≤A.length) (w : Width A n f d) (δ : Rat) (δ0 : 0<δ) :
    let μ := takeMean A n f
    δ^2 * takeMean A n (fun W => indicator (decide
      (δ≤f W-μ ∨ δ≤μ-f W))) ≤ (n:Rat)*d^2 := by
  dsimp only
  let μ := takeMean A n f
  rw [←uniform_scale]
  apply Rat.le_trans (uniform_mono nd fit (g := fun W => (f W-μ)^2) ?_)
  · exact uniform_variance_bound A n f d nd fit w
  · intro W _ _ _
    let z := f W-μ
    have opp : μ-f W = -z := by dsimp [z]; grind only
    change δ^2*indicator (decide (δ≤z ∨ δ≤ μ-f W)) ≤ z^2
    rw [opp]
    have pow2 (q : Rat) : q^2=q*q := by
      rw [show (2:Nat)=1+1 by rfl,Rat.pow_succ,Rat.pow_one]
    have neg2 : (-z)*(-z)=z*z := by grind only
    by_cases e : δ≤z ∨ δ≤ -z
    · have bit : indicator (decide (δ≤z ∨ δ≤ -z))=1 := by simp [indicator,e]
      rw [bit,Rat.mul_one,pow2,pow2]
      have l := Rat.le_of_lt δ0
      rcases e with h|h
      · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h l)
          (Rat.mul_le_mul_of_nonneg_left h (Rat.le_trans l h))
      · rw [←neg2]
        exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h l)
          (Rat.mul_le_mul_of_nonneg_left h (Rat.le_trans l h))
    · have bit : indicator (decide (δ≤z ∨ δ≤ -z))=0 := by simp [indicator,e]
      rw [bit,Rat.mul_zero,pow2]
      by_cases z0 : 0≤z
      · exact Rat.mul_nonneg z0 z0
      · rw [←neg2]
        exact Rat.mul_nonneg (by grind only) (by grind only)


/-- Exact conditional orientation center of the sampled unordered
matching. Each pair contributes half the sum of its two legal
orientations, not a product of two one-body means. -/
def matchingCenter (b : Nat) (Q : α→α→Bool) (W : List α) : Rat :=
  (permIndexScore b Q W+permIndexScore b (fun x y => Q y x) W)/2

theorem matching_center_width (A : List α) (b : Nat) (Q : α→α→Bool) :
    Width A (2*b) (matchingCenter b Q) 2 := by
  intro W size wn sub u hu v hv
  have h := close_add (perm_index_width A b Q W size wn sub u hu v hv)
    (perm_index_width A b (fun x y => Q y x) W size wn sub u hu v hv)
  have h₁ := Rat.mul_le_mul_of_nonneg_right h.1 (by decide +kernel : (0:Rat)≤2⁻¹)
  have h₂ := Rat.mul_le_mul_of_nonneg_right h.2 (by decide +kernel : (0:Rat)≤2⁻¹)
  constructor <;> unfold matchingCenter <;> simp only [Rat.div_def] <;> grind only

theorem matching_product_mean (A : List α) (b : Nat) (nd : A.Nodup) (len : A.length=2*b)
    (p q : α→Bool) :
    takeMean A (2*b) (matchingCenter b (fun x y => p x && q y)) =
      (b:Rat) * ((A.countP p:Rat)*(A.countP q:Rat) -
          (A.countP (fun x => p x && q x):Rat)) *
        ((A.length:Rat)⁻¹ * (((A.length-1:Nat):Rat)⁻¹)) := by
  unfold matchingCenter
  simp only [Rat.div_def]
  have e : (fun W => (permIndexScore b (fun x y => p x && q y) W +
      permIndexScore b (fun x y => p y && q x) W)*(2:Rat)⁻¹) =
      fun W => (2:Rat)⁻¹*(permIndexScore b (fun x y => p x && q y) W +
      permIndexScore b (fun x y => q x && p y) W) := by
    funext W
    rw [Rat.mul_comm]
    congr 2
    exact congrArg (fun Q => permIndexScore b Q W) (funext fun x => funext fun y => Bool.and_comm ..)
  rw [e,uniform_scale,uniform_add]
  unfold permIndexScore
  rw [paired_product_center A b nd len p q,paired_product_center A b nd len q p]
  have k : (fun x => q x && p x) = fun x => p x && q x := funext fun _ => Bool.and_comm ..
  rw [k,Rat.mul_comm (A.countP q:Rat) (A.countP p:Rat)]
  grind only

/-- The unordered matching concentrates about the calibrated product
center for one fixed true pair of original physical pools. The same
random permutation and the same labels are used throughout. -/
theorem matching_product_failure (A : List α) (b : Nat) (p q : α→Bool)
    (nd : A.Nodup) (len : A.length=2*b) (δ : Rat) (δ0 : 0<δ) :
    let f := matchingCenter b (fun x y => p x && q y)
    let μ := (b:Rat) * ((A.countP p:Rat)*(A.countP q:Rat) -
          (A.countP (fun x => p x && q x):Rat)) *
        ((A.length:Rat)⁻¹ * (((A.length-1:Nat):Rat)⁻¹))
    δ^2 * takeMean A (2*b) (fun W => indicator (decide
      (δ≤f W-μ ∨ δ≤μ-f W))) ≤ ((2*b:Nat):Rat)*4 := by
  have h := uniform_failure A (2*b) (matchingCenter b (fun x y => p x && q y)) 2 nd
    (by omega) (matching_center_width A b _) δ δ0
  dsimp only at h ⊢
  rw [matching_product_mean A b nd len p q] at h
  simpa only [show (2:Rat)^2=4 by decide +kernel] using h

end BHPT.PathCase.Relabel
