module
public import BHPT.PathChestVortex

@[expose] public section

/-! Deriving both uniform reach and the full first-layer density
from the *unoriented* tests on actual paired indices. The lower
bound for order eight is not an extra independent premise. -/
namespace BHPT.PathCase.Engine
variable {b j a m t k w : Nat} {E : ArcStock b} {C : Chest b j}
  {A : Direction b} {p : Rat}

def RawLinks (C : Chest b j) (p : Rat) (t : Nat) :=
  ∀ c B (h : Admissible c B),
    let T := original C c B h
    Near (T.raw C)
      (((2^T.poles.length:Nat):Rat) * (p^B.length*(b:Rat))) (((2*t:Nat):Rat)⁻¹*b)

theorem window_rat {x y z : Nat} (h : Window x y z) :
    Near (x:Rat) y z := by
  have u := Rat.natCast_le_natCast.mpr h.left
  have v := Rat.natCast_le_natCast.mpr h.right
  rw [Rat.natCast_add] at u v
  exact ⟨u,v⟩

theorem half_room {b t w : Nat} (tp : 0 < t) (good : 2*t ≤ w) :
    ((b/w:Nat):Rat) + ((2*t:Nat):Rat)⁻¹*b ≤ (t:Rat)⁻¹*b := by
  have h := Rat.natCast_pos.mpr tp
  have z := Nat.le_trans (Nat.mul_le_mul_right (b/w) good) (Nat.mul_div_le b w)
  have z' := Rat.natCast_le_natCast.mpr z
  rw [Rat.natCast_mul] at z'
  have v : 0 < ((2*t:Nat):Rat) := Rat.natCast_pos.mpr (by omega)
  apply Rat.le_of_mul_le_mul_left _ v
  rw [Rat.mul_add,←Rat.mul_assoc _ _ (b:Rat),Rat.mul_inv_cancel _ (Rat.ne_of_gt v),
    Rat.one_mul]
  have eq : ((2*t:Nat):Rat) * ((t:Rat)⁻¹*b) = 2*b := by
    rw [Rat.natCast_mul,Rat.natCast_ofNat,←Rat.mul_assoc,Rat.mul_assoc (2:Rat),
      Rat.mul_inv_cancel _ (Rat.ne_of_gt h)]
    grind
  rw [eq]
  grind

theorem released_density (q : C.Frame A) (base : RawLinks C p t)
    (tp : 0 < t) (good : 2*t ≤ w)
    (hitsOk : ∀ (L : List (Literal b j)) (h : Literal.Lawful L),
      L.length ≤ 8 → (Literal.test C L h).released C A (b/w)) :
    Regular (full C A) (List.finRange b) (List.finRange b) p (t:Rat)⁻¹ := by
  intro c B h _
  let T := original C c B h
  have size : (B.map (aimed (j:=j) c)).length ≤ 8 := by
    rw [List.length_map];exact h.1
  have a : T.released C A (b/w) := hitsOk _ (aimed_lawful c B h.2.1) size
  let d := 2^T.poles.length
  have d1 : 1 ≤ d := Nat.pow_pos (by decide)
  have d0 : 0 < (d:Rat) := Rat.natCast_pos.mpr d1
  have r := (window_rat a).symm
  rw [Rat.natCast_mul,Rat.natCast_mul] at r
  have u := r.combine (base c B h)
  have y : 1 ≤ (d:Rat) := Rat.natCast_le_natCast.mpr d1
  have e0 := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr
    (Rat.natCast_pos.mpr (by omega : 0 < 2*t)))) (Rat.natCast_nonneg (a:=b))
  have enlarge := Rat.mul_le_mul_of_nonneg_right y e0
  rw [Rat.one_mul] at enlarge
  have room := Rat.mul_le_mul_of_nonneg_left (half_room (b:=b) tp good) (Rat.le_of_lt d0)
  have z : (d:Rat) * ((b/w:Nat):Rat) + ((2*t:Nat):Rat)⁻¹*b ≤ d*((t:Rat)⁻¹*b) := by
    rw [Rat.mul_add] at room
    exact Rat.le_trans (Rat.add_le_add_left.mpr enlarge) room
  have v := u.grow z
  rw [List.length_finRange]
  change Near (countSites (full C A) c B) _ _
  rw [←read_links q h]
  exact ⟨Rat.le_of_mul_le_mul_left (by rw [Rat.mul_add];exact v.up) d0,
    Rat.le_of_mul_le_mul_left (by rw [Rat.mul_add];exact v.down) d0⟩

theorem lower_power (p : Rat) (hp : 0 ≤ p ∧ p ≤ 1)
    (k : Nat) (thick : 1 ≤ k*p) {n : Nat} (order : n ≤ 8) :
    1 ≤ ((k^8:Nat):Rat)*p^n := by
  have h (d : Nat) : 1 ≤ ((k^d:Nat):Rat)*p^d := by
    induction d with
    | zero => simp
    | succ d ih =>
      have x := Rat.mul_le_mul_of_nonneg_left thick
        (Rat.le_trans (by decide : (0:Rat) ≤ 1) ih)
      rw [Rat.mul_one] at x
      apply Rat.le_trans (Rat.le_trans ih x)
      rw [Nat.pow_succ,Rat.natCast_mul,Rat.pow_succ]
      grind
  have y := power01 p hp (8-n)
  have c := Rat.mul_le_mul_of_nonneg_left y.2 (power01 p hp n).1
  have mul (s t : Nat) : p^(s+t) = p^s * p^t := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.add_succ,Rat.pow_succ p (s+t),ih,Rat.pow_succ p t,Rat.mul_assoc]
  rw [Rat.mul_one,←mul,Nat.add_sub_of_le order] at c
  exact Rat.le_trans (h 8) (Rat.mul_le_mul_of_nonneg_left c Rat.natCast_nonneg)

theorem regular_reach (base : Regular E (List.finRange b) (List.finRange b) p (t:Rat)⁻¹)
    (hp : 0 ≤ p ∧ p ≤ 1) (kp : 0 < k) (thick : 1 ≤ k*p) (budget : 2*k^8 ≤ t) :
    Reach E (b/(2*k^8)) := by
  have kp' : 0 < k^8 := Nat.pow_pos kp
  have kp'' : 0 < 2*k^8 := Nat.mul_pos (by decide) kp'
  intro c B h
  have u := (base c B h (fun z _ => at_site.mpr (List.mem_finRange _))).down
  rw [List.length_finRange] at u
  have s := lower_power p hp k thick h.1
  have yp := Rat.natCast_pos.mpr kp''
  have a := Rat.mul_le_mul_of_nonneg_right s (Rat.natCast_nonneg (a:=b))
  have q := Rat.mul_le_mul_of_nonneg_left u (Rat.natCast_nonneg (a:=k^8))
  have inv := inv_less yp (Rat.natCast_le_natCast.mpr budget)
  have ue := Rat.mul_le_mul_of_nonneg_left inv (Rat.le_of_lt yp)
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt yp)] at ue
  have upper := Rat.mul_le_mul_of_nonneg_right ue (Rat.natCast_nonneg (a:=b))
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at upper
  have bound : b ≤ (2*k^8) * hits E c B (List.finRange b) := by
    apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat]
    grind
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.mul_div_le _ _) bound) kp''

end BHPT.PathCase.Engine
