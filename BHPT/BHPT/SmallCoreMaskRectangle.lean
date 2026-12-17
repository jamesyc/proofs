module
public import BHPT.SmallCoreMaskGram

@[expose] public section

/-! Polynomial-size mask statistics certify all rectangles. The same
calculation handles weights that were chosen after examining the mask. -/
namespace BHPT.SmallCore.MaskGram
open SafePairs
variable {b q : Nat}

def rowCount (mask : Fin b→Fin q→Bool) (i : Fin b) : Rat :=
  rowMass (List.finRange q) (bit mask i)

def overlapCount (mask : Fin b→Fin q→Bool) (i j : Fin b) : Rat :=
  rowMass (List.finRange q) (fun x => bit mask i x*bit mask j x)

theorem gram_from_counts (σ : Rat) (mask : Fin b→Fin q→Bool) (i j : Fin b) :
    gram σ mask i j=overlapCount mask i j-σ*rowCount mask i-σ*rowCount mask j+σ*σ*(q:Rat) := by
  unfold gram overlapCount rowCount
  let L := List.finRange q
  have expand (x : Fin q) :
      centered σ mask i x*centered σ mask j x =
        (bit mask i x*bit mask j x+(-(σ*bit mask i x)))+
          (-(σ*bit mask j x)+σ*σ) := by unfold centered; grind
  rw [rowMass_congr L _ _ (fun x _ => expand x)]
  rw [rowMass_add,rowMass_add,rowMass_add,rowMass_const,List.length_finRange]
  have minus (k : Fin b) : rowMass L (fun x => -(σ*bit mask k x)) = -(σ*rowMass L (bit mask k)) := by
    have eq (x : Fin q) : -(σ*bit mask k x)=(-σ)*bit mask k x := by grind
    rw [rowMass_congr L _ _ (fun x _ => eq x),rowMass_scale]
    grind
  rw [minus i,minus j]
  grind

theorem gram_diagonal (σ : Rat) (unit : 0≤σ ∧ σ≤1) (mask : Fin b→Fin q→Bool) (i : Fin b) :
    gram σ mask i i≤(q:Rat) := by
  have each (x : Fin q) : centered σ mask i x*centered σ mask i x≤1 := by
    unfold centered bit
    cases mask i x
    · simp only [Bool.false_eq_true,ite_false]
      have s := RatBounds.square_mono unit.1 unit.2
      grind
    · have s := RatBounds.square_mono (by grind : 0≤1-σ) (by grind : 1-σ≤1)
      simp only [ite_true]
      grind
  have a := rowMass_le (List.finRange q) _ (fun _ => 1) (fun x _ => each x)
  rw [rowMass_const,List.length_finRange,Rat.one_mul] at a
  exact a

theorem gram_off_diagonal (σ κ : Rat) (unit : 0≤σ ∧ σ≤1) (κ0 : 0≤κ)
    (mask : Fin b→Fin q→Bool) (i j : Fin b)
    (lo : σ*(q:Rat)-κ*(q:Rat)≤rowCount mask i)
    (lo' : σ*(q:Rat)-κ*(q:Rat)≤rowCount mask j)
    (hi : overlapCount mask i j≤σ*σ*(q:Rat)+κ*(q:Rat)) :
    gram σ mask i j≤(3*κ)*(q:Rat) := by
  rw [gram_from_counts]
  have a := Rat.mul_le_mul_of_nonneg_left lo unit.1
  have c := Rat.mul_le_mul_of_nonneg_left lo' unit.1
  have d := Rat.mul_le_mul_of_nonneg_right unit.2 (Rat.mul_nonneg κ0 (Rat.natCast_nonneg (a:=q)))
  grind

def weightedRectangle (σ : Rat) (mask : Fin b→Fin q→Bool) (I : List (Fin b))
    (w : Fin q→Rat) : Rat := rowMass (List.finRange q) (fun x => w x*column σ mask I x)

theorem weighted_square (σ e W : Rat) (mask : Fin b→Fin q→Bool) (I : List (Fin b))
    (id : I.Nodup) (w : Fin q→Rat) (wBound : ∀ x,0≤w x ∧ w x≤W) (W0 : 0≤W)
    (e0 : 0≤e) (single : ∀ i,gram σ mask i i≤(q:Rat))
    (pair : ∀ i j,i≠j→gram σ mask i j≤e*(q:Rat)) :
    weightedRectangle σ mask I w * weightedRectangle σ mask I w≤
      (W*W)*(q:Rat)*((I.length:Rat)*(q:Rat)+e*(q:Rat)*(I.length:Rat)*(I.length:Rat)) := by
  let L := List.finRange q
  let f := column σ mask I
  have cs := Nibble.rat_cauchy L (fun x => w x*f x)
  have picked := rowMass_le L (fun x => (w x*f x)*(w x*f x)) (fun x => (W*W)*(f x*f x))
    (fun x _ => by
      have a := wBound x
      have g := RatBounds.square_mono a.1 a.2
      have h := Rat.mul_le_mul_of_nonneg_right g (square_nonneg (f x))
      grind)
  rw [rowMass_scale] at picked
  have mp := Rat.mul_le_mul_of_nonneg_left picked (Rat.natCast_nonneg (a:=q))
  have ceil := gram_bound σ e mask I id e0 single pair
  have prev := Rat.mul_le_mul_of_nonneg_left ceil
    (Rat.mul_nonneg (Rat.mul_nonneg W0 W0) (Rat.natCast_nonneg (a:=q)))
  change weightedRectangle σ mask I w*weightedRectangle σ mask I w≤_
  have cp : weightedRectangle σ mask I w*weightedRectangle σ mask I w≤
    (q:Rat)*rowMass L (fun x => (w x*f x)*(w x*f x)) := by
      change weightedRectangle σ mask I w*weightedRectangle σ mask I w≤
        (L.length:Rat)*rowMass L (fun x => (w x*f x)*(w x*f x)) at cs
      rw [show L.length=q from List.length_finRange] at cs
      exact cs
  change (q:Rat)*rowMass L (fun x => (w x*f x)*(w x*f x)) ≤ _ at mp
  have h := Rat.le_trans cp mp
  change rowMass L (fun x => f x*f x)≤_ at ceil
  change _≤_ at prev
  grind

theorem from_pair_counts (σ κ ζ W : Rat) (mask : Fin b→Fin q→Bool)
    (I : List (Fin b)) (id : I.Nodup) (w : Fin q→Rat)
    (wBound : ∀ x,0≤w x ∧ w x≤W) (W0 : 0≤W)
    (unit : 0≤σ ∧ σ≤1) (κ0 : 0≤κ) (ζ0 : 0≤ζ)
    (pool : b≤22*q) (large : (44:Rat)≤ζ*ζ*(q:Rat))
    (accurate : 2904*κ≤ζ*ζ)
    (rows : ∀ i,σ*(q:Rat)-κ*(q:Rat)≤rowCount mask i)
    (pairs : ∀ i j,i≠j→overlapCount mask i j≤σ*σ*(q:Rat)+κ*(q:Rat)) :
    -(W*ζ*(q:Rat)*(q:Rat))≤weightedRectangle σ mask I w ∧
      weightedRectangle σ mask I w≤W*ζ*(q:Rat)*(q:Rat) := by
  let e := 3*κ
  have e0 : 0≤e := by unfold e; grind
  have each := gram_diagonal σ unit mask
  have pair (i j) (ne : i≠j) :=
    gram_off_diagonal σ κ unit κ0 mask i j (rows i) (rows j) (pairs i j ne)
  have sq := weighted_square σ e W mask I id w wBound W0 e0 each pair
  let n := (q:Rat)
  let k := (I.length:Rat)
  have n0 : 0≤n := Rat.natCast_nonneg
  have k0 : 0≤k := Rat.natCast_nonneg
  have count := id.length_le_of_subset (l₂:=List.finRange b) (fun _ _ => List.mem_finRange _)
  rw [List.length_finRange] at count
  have span := Rat.natCast_le_natCast.mpr (Nat.le_trans count pool)
  push_cast at span
  have factor₁ : k*n*n≤(1:Rat)/2*ζ*ζ*n*n*n*n := by
    have first := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right span n0) n0
    have second := Rat.mul_le_mul_of_nonneg_right large
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤1/2) n0) n0) n0)
    change 44≤ζ*ζ*n at large
    grind
  have factor₂ : e*n*n*k*k≤(1:Rat)/2*ζ*ζ*n*n*n*n := by
    have esk : k*k≤(22*n)*(22*n) := RatBounds.square_mono k0 span
    have front : 0≤e*n*n := Rat.mul_nonneg (Rat.mul_nonneg e0 n0) n0
    have first := Rat.mul_le_mul_of_nonneg_left esk front
    have t := Rat.mul_le_mul_of_nonneg_right accurate
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤1/2) n0) n0) n0) n0)
    dsimp only [e] at *
    grind
  have result : weightedRectangle σ mask I w*weightedRectangle σ mask I w ≤
      (W*ζ*n*n)*(W*ζ*n*n) := by
    have sum : n*(k*n+e*n*k*k) ≤ ζ*ζ*n*n*n*n := by grind
    have budget := Rat.mul_le_mul_of_nonneg_left sum (Rat.mul_nonneg W0 W0)
    change weightedRectangle σ mask I w*weightedRectangle σ mask I w≤
      W*W*n*(k*n+e*n*k*k) at sq
    grind
  have bound0 : 0≤W*ζ*n*n := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg W0 ζ0) n0) n0
  let h := weightedRectangle σ mask I w
  change -(W*ζ*n*n)≤h ∧ h≤W*ζ*n*n
  change h*h≤_ at result
  constructor
  · by_cases g : -(W*ζ*n*n)≤h
    · exact g
    · have pos : 0<(-h)-(W*ζ*n*n) := by grind
      have pos' : 0<(-h)+(W*ζ*n*n) := by grind
      have contradiction := Rat.mul_pos pos pos'
      grind
  · by_cases g : h≤W*ζ*n*n
    · exact g
    · have pos : 0<h-(W*ζ*n*n) := by grind
      have pos' : 0<h+(W*ζ*n*n) := by grind
      have contradiction := Rat.mul_pos pos pos'
      grind

/-- The actual VL rectangle is the special case w=1_Y. -/
theorem rectangle_from_pair_counts (σ κ ζ : Rat) (mask : Fin b→Fin q→Bool)
    (I : List (Fin b)) (Y : List (Fin q)) (id : I.Nodup) (yd : Y.Nodup)
    (unit : 0≤σ ∧ σ≤1) (κ0 : 0≤κ) (ζ0 : 0≤ζ)
    (pool : b≤22*q) (large : (44:Rat)≤ζ*ζ*(q:Rat))
    (accurate : 2904*κ≤ζ*ζ)
    (rows : ∀ i,σ*(q:Rat)-κ*(q:Rat)≤rowCount mask i)
    (pairs : ∀ i j,i≠j→overlapCount mask i j≤σ*σ*(q:Rat)+κ*(q:Rat)) :
    -(ζ*(q:Rat)*(q:Rat))≤discrepancy σ mask I Y ∧
      discrepancy σ mask I Y≤ζ*(q:Rat)*(q:Rat) := by
  let w := fun x : Fin q => if x∈Y then (1:Rat) else 0
  have range (x : Fin q) : 0≤w x ∧ w x≤1 := by unfold w; split <;> decide
  have checked := from_pair_counts σ κ ζ 1 mask I id w range (by decide) unit κ0 ζ0 pool large accurate rows pairs
  have equal : weightedRectangle σ mask I w=discrepancy σ mask I Y := by
    let F := (List.finRange q).filter (fun x => decide (x∈Y))
    have perm : F.Perm Y := (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) yd).mpr
      (by intro x; simp)
    have h := rowMass_perm perm (column σ mask I)
    rw [rowMass_filter] at h
    unfold weightedRectangle discrepancy
    rw [←h]
    apply rowMass_congr
    intro x _
    by_cases z : x∈Y <;> simp [w,z,Rat.one_mul,Rat.zero_mul]
  simpa only [equal,Rat.one_mul] using checked

end BHPT.SmallCore.MaskGram
