module
public import BHPT.AtomDecompAIpins

@[expose] public section

/-! At most n chargeable positions when at least one installation
is old or new. With no anchor, the extra position is explicitly
paid using (κ−μ)v≥2; no asymptotic approximation is used. -/
namespace BHPT.AtomPrep.PinMerge.SSeat
open Binary Coins Nibble PinColor
variable {v n N t : Nat} {κ μ : Rat}

def unit (v : Nat) (κ : Rat) := (2-κ)*(v:Rat)⁻¹

theorem room (v0 : 0<v) (k0 : 0<κ) (k1 : κ≤1)
    (units : 2*N≤v+t) (pay : 2*(t:Rat)≤(κ-μ)*(v:Rat)) :
    unit v κ*(N:Rat)≤1-μ/2 := by
  have vo := Rat.natCast_pos.mpr v0
  have saved := Rat.mul_inv_cancel _ (Rat.ne_of_gt vo)
  have gap := Rat.div_mul_cancel (a:=μ) (by decide : (2:Rat)≠0)
  have cap := Rat.natCast_le_natCast.mpr units
  rw [Rat.natCast_mul,Rat.natCast_add,show ((2:Nat):Rat)=2 by decide] at cap
  have u := Rat.mul_le_mul_of_nonneg_left cap (show 0≤2-κ by grind)
  have q := Rat.mul_le_mul_of_nonneg_right (show 2-κ≤2 by grind)
    (show (0:Rat)≤t from Rat.natCast_nonneg)
  have z : (2-κ)*(2*(N:Rat))≤(2-μ)*(v:Rat) := by grind
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos (show (0:Rat)<2 by decide) vo)
  unfold unit
  have e := congrArg (fun w => w*((2-κ)*(2*(N:Rat)))) saved
  have a := congrArg (fun w => w*(v:Rat)) gap
  grind

theorem paid (order : v=2*n+1) (k0 : 0<κ) (k1 : κ≤1)
    (units : N≤n+1) (pay : 2≤(κ-μ)*(v:Rat)) :
    unit v κ*(N:Rat)≤1-μ/2 := by
  apply room (t:=1) (by omega) k0 k1 (by omega)
  simpa only [show ((1:Nat):Rat)=1 by decide,Rat.mul_one] using pay

theorem reserved (order : v=2*n+1) (k0 : 0<κ) (k1 : κ≤1) (units : N≤n) :
    unit v κ*(N:Rat)≤1-κ/2 := by
  apply room (t:=0) (by omega) k0 k1 (by omega)
  simp only [show ((0:Nat):Rat)=0 by decide,Rat.mul_zero,Rat.sub_self,Rat.zero_mul,Rat.le_refl]

def bill (s : List α) (f : α→Fin v→Rat) (y : Fin v) :=
  (s.map fun x => f x y*(v:Rat)⁻¹).sum

theorem bill_bound (s : List α) (f : α→Fin v→Rat) (y : Fin v)
    (v0 : 0<v) (b : ∀ x∈s,f x y≤2-κ) :
    bill s f y ≤ unit v κ*(s.length:Rat) := by
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  have q := rat_sum_map_le s (fun x => f x y*(v:Rat)⁻¹) (fun _ => unit v κ)
    (fun x m => Rat.mul_le_mul_of_nonneg_right (b x m) inv)
  rw [rat_sum_const,Rat.mul_comm (s.length:Rat)] at q
  exact q

theorem bill_nonneg (s : List α) (f : α→Fin v→Rat) (y : Fin v)
    (v0 : 0<v) (b : ∀ x∈s,0≤f x y) : 0≤bill s f y := by
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  have q := rat_sum_map_le s (fun _ => 0) (fun x => f x y*(v:Rat)⁻¹)
    (fun x m => Rat.mul_nonneg (b x m) inv)
  rw [rat_sum_const,Rat.mul_zero] at q
  exact q

end BHPT.AtomPrep.PinMerge.SSeat
