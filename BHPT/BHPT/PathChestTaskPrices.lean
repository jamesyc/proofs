module
public import BHPT.PathChestSlotSlope

@[expose] public section

namespace BHPT.PathCase
open Engine Linear Engine.Cascade Engine.Measure
variable {b j t P Q r H k a : Nat} {C : Chest b j} {p : Rat} {δ : Role → Rat}
  {L : List (Triangle b)}

namespace ChestProfile
variable (h : ChestProfile b j r P Q p δ)
include h

theorem free_price :
    ((Q:Rat)*b)*(p*(δ .x*δ .y)*b) = (P:Rat)*j*r := by
  calc
    _ = (δ .x*δ .y*Q)*(p*b*b) := by grind only
    _ = _ := by rw [h.free,h.arcs];grind only

theorem task_cast {m : Nat}
    (q : 300*(p*(δ .x*δ .y)*b) ≤ 301*(m:Rat) ∧
      300*(m:Rat) ≤ 301*(p*(δ .x*δ .y)*b)) :
    300*(P*j*r) ≤ 301*(Q*b*m) ∧ 300*(Q*b*m) ≤ 301*(P*j*r) := by
  have d := Rat.mul_nonneg (Rat.natCast_nonneg (a:=Q)) (Rat.natCast_nonneg (a:=b))
  have left := lt_scale q.1 d
  have right := lt_scale q.2 d
  rw [scale_permute,h.free_price] at left
  rw [scale_permute _ 301,h.free_price] at right
  constructor <;> apply Rat.natCast_le_natCast.mp <;>
    simp only [Rat.natCast_mul,Rat.natCast_ofNat] <;> grind only

theorem projected_price : ((b:Rat)*b)*(p*δ .z*b) = (j:Rat)*r*r := by
  calc
    _ = (p*b*b)*(δ .z*b) := by grind only
    _ = _ := by rw [h.pending,h.arcs]

theorem projected_cast {m : Nat} (q : 300*(m:Rat) ≤ 301*(p*δ .z*b)) :
    300*(b*b*m) ≤ 301*(j*r*r) := by
  have t0 := Rat.natCast_nonneg (a:=b)
  have z := lt_scale q (Rat.mul_nonneg t0 t0)
  rw [scale_permute _ 301,h.projected_price] at z
  apply Rat.natCast_le_natCast.mp
  simp only [Rat.natCast_mul,Rat.natCast_ofNat]
  grind only

theorem side_limit (s : Bounds t P Q b j r H) (g : Fin j) (w : Bool) :
    target p δ (some g) (side w) ≤ p*δ .z := by
  apply lt_scale _ (h.density s).1
  cases w
  · change δ .y * δ .z ≤ δ .z
    simpa only [Rat.one_mul] using rt (h.bounds .y).2 (h.bounds .z).1
  · change δ .z * δ .x ≤ δ .z
    simpa only [Rat.mul_one] using lt_scale (h.bounds .x).2 (h.bounds .z).1

end ChestProfile

end BHPT.PathCase
