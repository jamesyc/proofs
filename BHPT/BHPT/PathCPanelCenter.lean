module
public import BHPT.PathDLinearPack
public import BHPT.PathCaseJ1MateCatalogue

@[expose] public section

/-! The finite matching mean is NOT the product of its measured
marginals. Pay its exact diagonal and denominator correction before
passing to a prescribed product centre. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine Relabel ConditionalBanks
variable {b : Nat}
local notation "V" => Fin (hostOrder b)

def fee (b : Nat) (A : List V) (p q : V→Bool) :=
  (b:Rat)*((A.countP p:Rat)*(A.countP q:Rat) -
    (A.countP (fun x => p x && q x):Rat))*
      ((A.length:Rat)⁻¹*(((A.length-1:Nat):Rat)⁻¹))

private theorem square {x y u v ξ n : Rat}
    (a : 0≤u ∧ u≤1) (nx : 0≤n) (ny : 0≤y ∧ y≤n) (e : 0≤ξ)
    (xp : Near x (u*n) ξ) (yp : Near y (v*n) ξ) :
    Near (x*y) (u*v*n*n) (n*(ξ+ξ)) := by
  have p := xp.scale ny.1
  rw [Rat.mul_comm y x,Rat.mul_comm y (u*n)] at p
  have q := yp.scale (Rat.mul_nonneg a.1 nx)
  have l := Rat.mul_le_mul_of_nonneg_right ny.2 e
  have f := Rat.mul_le_mul_of_nonneg_right a.2 nx
  rw [Rat.one_mul] at f
  have k := Rat.mul_le_mul_of_nonneg_right f e
  have eq : u*n*(v*n) = u*v*n*n := by grind only
  rw [eq] at q
  exact (p.combine q).grow (by grind only)

private theorem remove_diagonal {x r n h ξ u v : Rat}
    (p : Near x (u*v*n*n) (n*(ξ+ξ))) (nx : 0≤n) (d : n=h+1)
    (a : 0≤u ∧ u≤1) (c : 0≤v ∧ v≤1) (charge : 0≤r ∧ r≤n) :
    Near (x-r) (u*v*n*h) (n*(ξ+ξ+1)) := by
  have w := Rat.mul_nonneg (Rat.mul_nonneg a.1 c.1) nx
  have f := Rat.mul_le_mul_of_nonneg_right a.2 c.1
  rw [Rat.one_mul] at f
  have z := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans f c.2) nx
  rw [Rat.one_mul] at z
  obtain ⟨up,down⟩ := p
  have e : u*v*n*n=u*v*n*h+u*v*n := by
    calc
      u*v*n*n = u*v*n*(h+1) := congrArg (fun t => u*v*n*t) d
      _ = _ := by rw [Rat.mul_add,Rat.mul_one]
  rw [e] at up down
  rw [Rat.mul_add n (ξ+ξ) 1,Rat.mul_one]
  exact ⟨by grind only,by grind only⟩

private theorem scale_back {x y w t n h : Rat}
    (p : Near x (y*n*h) (n*t)) (nn : 0<n) (hh : 0<h)
    (w0 : 0≤w) (cap : w≤h) (t0 : 0≤t) :
    Near (w*x*(n⁻¹*h⁻¹)) (y*w) t := by
  have q := p.scale w0
  have fit := Rat.mul_le_mul_of_nonneg_right cap (Rat.mul_nonneg (Rat.le_of_lt nn) t0)
  have a : w*(y*n*h)=n*h*(y*w) := by grind only
  have f : h*(n*t)=n*h*t := by grind only
  rw [a] at q
  rw [f] at fit
  have den := Rat.mul_pos nn hh
  have paid := (q.grow fit).scale (Rat.le_of_lt (Rat.inv_pos.mpr den))
  rw [←Rat.mul_assoc _ _ (y*w),←Rat.mul_assoc _ _ t,Rat.inv_mul_cancel _ (Rat.ne_of_gt den),
    Rat.one_mul,Rat.one_mul,Rat.mul_comm _ (w*x),Rat.inv_mul_rev,Rat.mul_comm h⁻¹ n⁻¹] at paid
  exact paid

theorem centered {A : List V} {p q : V→Bool} {ξ u v : Rat}
    (len : A.length=2*b) (b0 : 1≤b) (a : 0≤u ∧ u≤1)
    (c : 0≤v ∧ v≤1) (e : 0≤ξ)
    (xp : Near (A.countP p:Rat) (u*(A.length:Rat)) ξ)
    (yp : Near (A.countP q:Rat) (v*(A.length:Rat)) ξ) :
    Near (fee b A p q) (u*v*(b:Rat)) (ξ+ξ+1) := by
  have d : (A.length:Rat) = ((A.length-1:Nat):Rat)+1 := by
    exact (congrArg Nat.cast (show A.length = A.length-1+1 by omega)).trans
      (by rw [Rat.natCast_add,Rat.natCast_ofNat])
  have sq := square a Rat.natCast_nonneg
    ⟨Rat.natCast_nonneg,Rat.natCast_le_natCast.mpr List.countP_le_length⟩ e xp yp
  apply scale_back
    (remove_diagonal sq Rat.natCast_nonneg d a c
      ⟨Rat.natCast_nonneg,Rat.natCast_le_natCast.mpr List.countP_le_length⟩)
    (Rat.natCast_pos.mpr (by omega)) (Rat.natCast_pos.mpr (by omega))
    Rat.natCast_nonneg (Rat.natCast_le_natCast.mpr (by omega))
  grind only

end BHPT.PathCase.StageG.CPanel
