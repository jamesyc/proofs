module
public import BHPT.SmallCoreGreedyMaskedBounds
public import BHPT.InfluenceCauchy

@[expose] public section

/-! Control all mask rectangles from individual rows and ordered
pair intersections. This reduces the rectangle input to polynomially
many physical mask statistics without weakening the estimate. -/
namespace BHPT.SmallCore.MaskGram
open SafePairs

variable {b q : Nat}


def bit (mask : Fin b→Fin q→Bool) (i : Fin b) (x : Fin q) : Rat :=
  if mask i x then 1 else 0

def centered (σ : Rat) (mask : Fin b→Fin q→Bool) (i : Fin b) (x : Fin q) : Rat :=
  bit mask i x-σ

def gram (σ : Rat) (mask : Fin b→Fin q→Bool) (i j : Fin b) : Rat :=
  rowMass (List.finRange q) fun x => centered σ mask i x * centered σ mask j x

def column (σ : Rat) (mask : Fin b→Fin q→Bool) (I : List (Fin b)) (x : Fin q) : Rat :=
  rowMass I fun i => centered σ mask i x

def discrepancy (σ : Rat) (mask : Fin b→Fin q→Bool) (I : List (Fin b)) (Y : List (Fin q)) : Rat :=
  rowMass Y (column σ mask I)

theorem rowMass_swap (A : List α) (B : List β) (f : α→β→Rat) :
    rowMass A (fun i => rowMass B (f i)) = rowMass B (fun x => rowMass A (fun i => f i x)) := by
  induction A with
  | nil =>
    change 0=rowMass B (fun _ => 0)
    rw [rowMass_const,Rat.zero_mul]
  | cons i A ih =>
    change rowMass B (f i)+rowMass A (fun i => rowMass B (f i)) =
      rowMass B (fun x => f i x+rowMass A (fun i => f i x))
    rw [rowMass_add,ih]

theorem gram_exact (σ : Rat) (mask : Fin b→Fin q→Bool) (I : List (Fin b)) :
    rowMass (List.finRange q) (fun x => column σ mask I x * column σ mask I x)=
      rowMass I (fun i => rowMass I (gram σ mask i)) := by
  let v := centered σ mask
  have point (x : Fin q) :
      column σ mask I x*column σ mask I x = rowMass I (fun i => rowMass I (fun j => v i x*v j x)) := by
    have forI (i : Fin b) : rowMass I (fun j => v i x*v j x) = v i x*column σ mask I x :=
      rowMass_scale I _ _
    rw [rowMass_congr I _ _ (fun i _ => forI i)]
    have swap (i : Fin b) : v i x*column σ mask I x = column σ mask I x*v i x := Rat.mul_comm _ _
    rw [rowMass_congr I _ _ (fun i _ => swap i),rowMass_scale]
    rfl
  rw [rowMass_congr (List.finRange q) _ _ (fun x _ => point x),rowMass_swap]
  apply rowMass_congr
  intro i _
  exact rowMass_swap _ _ _

theorem rat_point_mass [DecidableEq α] (L : List α) (nd : L.Nodup) (x : α) (w : Rat) :
    rowMass L (fun y => if x=y then w else 0)=if x∈L then w else 0 :=
  rowMass_point L nd x w

theorem gram_row_bound (σ e : Rat) (mask : Fin b→Fin q→Bool) (I : List (Fin b)) (nd : I.Nodup)
    (e0 : 0≤e) (single : ∀ i,gram σ mask i i≤(q:Rat))
    (pair : ∀ i j,i≠j→gram σ mask i j≤e*(q:Rat)) (i : Fin b) (has : i∈I) :
    rowMass I (gram σ mask i)≤(q:Rat)+(I.length:Rat)*(e*(q:Rat)) := by
  have q0 : (0:Rat)≤(q:Rat) := Rat.natCast_nonneg
  have term :=
    rowMass_le I (gram σ mask i) (fun j => (if i=j then (q:Rat) else 0)+e*(q:Rat)) (fun j _ => by
      by_cases h : i=j
      · subst j
        rw [ite_eq_left rfl]
        have a := single i
        have b := Rat.mul_nonneg e0 q0
        grind
      · rw [ite_eq_right h,Rat.zero_add]
        exact pair i j h)
  rw [rowMass_add,rat_point_mass I nd i _,ite_eq_left has,rowMass_const] at term
  simpa only [Rat.mul_comm (e*(q:Rat))] using term

theorem gram_bound (σ e : Rat) (mask : Fin b→Fin q→Bool) (I : List (Fin b)) (nd : I.Nodup)
    (e0 : 0≤e) (single : ∀ i,gram σ mask i i≤(q:Rat))
    (pair : ∀ i j,i≠j→gram σ mask i j≤e*(q:Rat)) :
    rowMass (List.finRange q) (fun x => column σ mask I x*column σ mask I x)≤
      (I.length:Rat)*(q:Rat)+e*(q:Rat)*(I.length:Rat)*(I.length:Rat) := by
  have h := rowMass_le I _ (fun _ => (q:Rat)+(I.length:Rat)*(e*(q:Rat)))
    (fun i im => gram_row_bound σ e mask I nd e0 single pair i im)
  rw [rowMass_const,←gram_exact σ mask I] at h
  grind

theorem square_nonneg (v : Rat) : 0≤v*v := by
  by_cases h : 0≤v
  · exact Rat.mul_nonneg h h
  · have g : 0≤-v := by grind
    have s := Rat.mul_nonneg g g
    grind

theorem subrectangle_square (σ e : Rat)
    (mask : Fin b→Fin q→Bool) (I : List (Fin b)) (Y : List (Fin q))
    (id : I.Nodup) (yd : Y.Nodup)
    (e0 : 0≤e) (single : ∀ i,gram σ mask i i≤(q:Rat))
    (pair : ∀ i j,i≠j→gram σ mask i j≤e*(q:Rat)) :
    discrepancy σ mask I Y * discrepancy σ mask I Y≤
      (q:Rat)*((I.length:Rat)*(q:Rat)+e*(q:Rat)*(I.length:Rat)*(I.length:Rat)) := by
  let L := List.finRange q
  let f := column σ mask I
  let F := L.filter fun x => decide (x∈Y)
  have same : F.Perm Y :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) yd).mpr (by intro x; simp)
  have squareY : rowMass Y (fun x => f x*f x)≤rowMass L (fun x => f x*f x) := by
    rw [←rowMass_perm same,rowMass_filter]
    apply rowMass_le
    intro x _
    split
    · exact Rat.le_refl
    · exact square_nonneg _
  have cs := Nibble.rat_cauchy Y f
  have ycap : Y.length≤q := by
    have lt := yd.length_le_of_subset (l₂:=L) (fun _ _ => List.mem_finRange _)
    simpa only [L,List.length_finRange] using lt
  have nonneg : 0≤rowMass L (fun x => f x*f x) := by
    have a := rowMass_le L (fun _ => 0) _ (fun x _ => square_nonneg (f x))
    rwa [rowMass_const,Rat.zero_mul] at a
  have h₁ := Rat.mul_le_mul_of_nonneg_left squareY (Rat.natCast_nonneg (a:=Y.length))
  have h₂ := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr ycap) nonneg
  have h₃ := Rat.mul_le_mul_of_nonneg_left (gram_bound σ e mask I id e0 single pair)
    (Rat.natCast_nonneg (a:=q))
  exact Rat.le_trans cs (Rat.le_trans h₁ (Rat.le_trans h₂ h₃))

end BHPT.SmallCore.MaskGram
