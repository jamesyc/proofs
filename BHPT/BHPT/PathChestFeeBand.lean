module
public import BHPT.PathChestFeePrecision

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine Engine.Linear Engine.Cascade
variable {b j r g n t H P Q W N : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {S : List (Fin j × Fin b)} {F : FStock L j} {M : Fin j → List (Fin (hostOrder b))}
  {J : FProgram (hostOrder b) g n} {p : Rat}

variable {z y : Rat} {a d m : Nat}

theorem Adequacy.price (acc : Adequacy t H b z) (tp : 0 < t)
    (support : b ≤ fourth t*y) : (H:Rat)*z ≤ y := by
  have p := Rat.natCast_pos.mpr tp
  have q : 0 < square t := Rat.mul_pos p p
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos q q)
  have v := Rat.le_trans acc.covers support
  unfold fourth at v
  grind only

theorem as_band (spec : d*y = (a:Rat)) (pay : H*z ≤ y) (h : Near m y z) :
    Band H a d m := by
  have price := lt_scale pay (Rat.natCast_nonneg (a:=d))
  have law := rt (Rat.natCast_nonneg (a:=H)) (Rat.natCast_nonneg (a:=d))
  rw [Rat.zero_mul] at law
  have up := lt_scale h.up law
  have lo := lt_scale h.down law
  have line : (H:Rat)*d*y = H*(a:Rat) := by rw [Rat.mul_assoc,spec]
  constructor <;> apply Rat.natCast_le_natCast.mp <;>
    simp only [Rat.natCast_mul,Rat.natCast_add] <;> grind only

theorem Adequacy.band (acc : Adequacy t H b z) (tp : 0 < t)
    (support : b ≤ fourth t*y) (spec : d*y = (a:Rat)) (h : Near m y z) :
    Band H a d m :=
  as_band spec (acc.price tp support) h

theorem no_gap (h : 1 ≤ (t:Rat)*p) (f : Rat) (k : 0 ≤ f) :
    f ≤ t*(p*f) := by
  rw [←Rat.mul_assoc]
  have q := rt h k
  rw [Rat.one_mul] at q
  exact q

theorem four_floor {d f e : Rat} (x : b ≤ (t:Rat)*j)
    (lo : 1 ≤ t*d) (mid : 1 ≤ t*f) (hi : 1 ≤ t*e) :
    b ≤ fourth t*(d*f*e*j) := by
  have z := Rat.natCast_nonneg (a:=b)
  have p := no_gap lo _ (Rat.le_trans z x)
  have q := no_gap mid _ (Rat.le_trans z (Rat.le_trans x p))
  have r := no_gap hi _ (Rat.le_trans z (Rat.le_trans x (Rat.le_trans p q)))
  unfold fourth square
  grind only

theorem square_floor (lo : 1 ≤ square t*p) :
    b ≤ fourth t*(p*p*b) := by
  have p := multiply lo lo (by decide) (show 0 ≤ square t*p by grind only)
  have q := rt p (Rat.natCast_nonneg (a:=b))
  unfold fourth
  grind only

end BHPT.PathCase.StageG
