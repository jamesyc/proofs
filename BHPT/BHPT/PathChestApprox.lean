module
public import BHPT.PathChestDraw

@[expose] public section

/-! Absolute tolerance on a pair of quantities. Normalization is
always explicit, so a tolerance cannot be reused at a smaller
population without a scale comparison. -/

namespace BHPT.PathCase.Engine

structure Near (x y r : Rat) : Prop where
  up : x ≤ y+r
  down : y ≤ x+r

namespace Near
variable {x y z n u v p q f d r h : Rat}

theorem refl (x : Rat) : Near x x 0 := by
  constructor <;> rw [Rat.add_zero] <;> exact Rat.le_refl

theorem symm (a : Near x y r) : Near y x r := ⟨a.down,a.up⟩

theorem grow (a : Near x y r) (e : r ≤ h) : Near x y h :=
  ⟨Rat.le_trans a.up (Rat.add_le_add_left.mpr e),
    Rat.le_trans a.down (Rat.add_le_add_left.mpr e)⟩

theorem scale (a : Near x y r) (p0 : 0 ≤ p) : Near (p*x) (p*y) (p*r) := by
  have u := Rat.mul_le_mul_of_nonneg_left a.up p0
  have v := Rat.mul_le_mul_of_nonneg_left a.down p0
  rw [Rat.mul_add] at u v
  exact ⟨u,v⟩

theorem combine (a : Near x y r) (b : Near y z h) : Near x z (r+h) := by
  rcases a with ⟨au,ad⟩
  rcases b with ⟨bu,bd⟩
  constructor <;> grind

theorem outside (t : Near u (p*n) r) (eq : u + v = n) : Near v ((1-p)*n) r := by
  rcases t with ⟨up,down⟩
  constructor <;> grind

theorem rescale {a b : Rat} (hits : Near a (p*x) r) (size : Near u (p*n) r)
    (p0 : 0 ≤ p) (base : Near x (q*n) (d*n)) (frac : 0 ≤ q ∧ q ≤ 1)
    (err : 0 ≤ d ∧ d ≤ 1) (r0 : 0 ≤ r)
    (larger : 3*r ≤ (b-d)*u) :
    Near a (q*u) (b*u) := by
  have qerr := Rat.mul_le_mul_of_nonneg_right frac.2 r0
  have derr := Rat.mul_le_mul_of_nonneg_right err.2 r0
  have one := hits.combine (base.scale p0)
  have two := size.symm.scale frac.1
  have three := size.scale err.1
  rw [←Rat.mul_assoc p q,Rat.mul_comm p q,Rat.mul_assoc q p] at one
  have all := one.combine two
  have t := three.down
  apply all.grow
  grind

theorem from_scaled {a b δ : Rat} (n0 : 0 < n)
    (h : -δ < n⁻¹*a - n⁻¹*b ∧ n⁻¹*a - n⁻¹*b < δ) :
    Near a b (δ*n) := by
  have h1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h.1) (Rat.le_of_lt n0)
  have h2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h.2) (Rat.le_of_lt n0)
  have id := Rat.mul_inv_cancel _ (Rat.ne_of_gt n0)
  have s : n*(n⁻¹*a - n⁻¹*b) = a-b := by
    calc
      _ = n*n⁻¹*a - n*n⁻¹*b := by grind
      _ = _ := by rw [id,Rat.one_mul,Rat.one_mul]
  rw [s] at h1 h2
  constructor <;> grind

end Near

theorem choose_block {α : Type} [DecidableEq α] {a : Nat} (ha : 1 ≤ a)
    (L : List α) (nd : L.Nodup) (big : shrinkCut a ≤ L.length)
    (tests : List (α → Bool)) (few : tests.length ≤ L.length^20) :
    ∃ ω : α → Bool, ∀ p ∈ tests,
      Near ((L.filter ω).countP p) ((a:Rat)⁻¹*(L.countP p:Rat))
        (stepError a L.length * L.length) := by
  have np : 0 < L.length := Nat.lt_of_lt_of_le (by decide : 0 < 1024) (dyadic_index ha big).2.2
  have pos : 0 < (a:Rat) := Rat.natCast_pos.mpr ha
  have law : 0 ≤ (a:Rat)⁻¹ ∧ (a:Rat)⁻¹ ≤ 1 := by
    have t := Rat.natCast_le_natCast.mpr ha
    have id := Rat.mul_inv_cancel _ (Rat.ne_of_gt pos)
    refine ⟨Rat.le_of_lt (Rat.inv_pos.mpr pos), Rat.le_of_mul_le_mul_left ?_ pos⟩
    rw [id,Rat.mul_one]
    exact t
  obtain ⟨ω,_,ok⟩ := sample_log ha big L (fun _ => (a:Rat)⁻¹) tests
    (fun p => Coins.score (Draw.terms L np p)) nd (fun _ _ => law)
    few (fun f _ => Draw.width np f nd _ law)
  refine ⟨ω,fun p hp => ?_⟩
  have h := ok p hp
  rw [Draw.outcome np p,Draw.average np p nd] at h
  exact Near.from_scaled (Rat.natCast_pos.mpr np) h

end BHPT.PathCase.Engine
