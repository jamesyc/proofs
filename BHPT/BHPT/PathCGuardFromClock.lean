module
public import BHPT.PathCShortGuards
public import BHPT.PathERateClock
public import BHPT.PathECanonicalGuest

@[expose] public section

namespace BHPT.PathCase.StageG.CPanel
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPrecharge
variable {c d k b m : Nat} (U : Orders c d k)
  {Fam : Family m} {B : (i : Fin m)→BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
local notation "V" => Fin (hostOrder b)

theorem c_guards_by_clock (large : U.threshold≤b) {o : V} {raw : Fin m→V→Bool}
    {f : Fin (U.long b)→Fin m} {tag : Fin m→Bool} {ξ uF cₑ θ : Rat} {r : Nat}
    (R : LaunchReads I o raw f tag (U.rows b) ξ (U.physicalDensity b) (U.sevenFree b) uF cₑ
      (U.canonicalGuest b).Y (U.canonicalGuest b).Z r)
    (rad : (oddRadius (hostOrder b):Rat)≤θ*(hostOrder b:Rat))
    (one : 1≤θ*(hostOrder b:Rat))
    (count : ξ≤40*θ*(hostOrder b:Rat))
    (reach : 46*θ≤U.shortCoreFloor) (width : 104*θ*U.ePoolInv≤1) :
    let J2 := (List.finRange m).filter tag
    J2.Nodup ∧
    (∀ x y,x≠y→x≠o→y≠o→5*oddRadius (hostOrder b)+1≤
      (J2.filter (fun a=>raw a x && raw a y)).length) ∧
    (∀ a∈J2,∀ X : List V,X.Nodup→X.length≤2→(∀ x∈X,x≠o)→
      64*oddRadius (hostOrder b)<(PathMenu.eligible (k:=0) I.residual (fun _=>raw a) 0 X).length) := by
  let N := (hostOrder b:Rat)
  let Q := U.canonicalGuest b
  let p := U.physicalDensity b
  let u := U.sevenFree b
  let B := (b:Rat)
  have n0 : 0<N := Rat.natCast_pos.mpr (by unfold hostOrder;omega)
  have G := U.sevenFree_unit large
  have P := U.path_density_unit large
  have u0 : 0≤u := Rat.le_trans (Rat.le_of_lt (U.beforeFree_pos large)) G.1
  have e := U.e_nominal_roster_floors large (Q:=Q) G.1 G.2 rfl rfl rfl
  have mask : U.shortCoreFloor*N≤Q.Y := by
    apply Rat.le_of_mul_le_mul_right _ n0
    change U.shortCoreFloor*N*N≤Q.Y*N
    have p := Rat.mul_le_mul_of_nonneg_right e.2.1 e.1.1
    rw [Rat.mul_comm N Q.Y] at p
    have h : U.shortCoreFloor*N*N≤Q.jobs*Q.Y := by
      simpa only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.mul_assoc] using e.2.2.2
    exact Rat.le_trans h p
  have charge := Rat.mul_le_mul_of_nonneg_right reach (Rat.le_of_lt n0)
  have stock : ((5*oddRadius (hostOrder b)+1:Nat):Rat)+ξ≤Q.Y := by
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
    change ξ≤40*θ*N at count
    change (oddRadius (hostOrder b):Rat)≤θ*N at rad
    change 1≤θ*N at one
    grind only
  have pool := U.e_pool_inverse large G.1
  let D := U.paidDensity large
  let K := U.ePoolInv
  have DD : D^2≤p^2 := scale_power_mono (Rat.le_of_lt (U.paidDensity_unit large).1)
    (U.paidDensity_unit large).2 2
  have pp := Rat.mul_le_mul_of_nonneg_left DD (Rat.mul_nonneg u0 (Rat.natCast_nonneg (a:=b)))
  have upper := Rat.le_trans pool
    (Rat.mul_le_mul_of_nonneg_left pp (Rat.le_of_lt U.ePoolInv_pos))
  have half : 104*θ*N≤u*B*p^2 := by
    apply Rat.le_of_mul_le_mul_right _ U.ePoolInv_pos
    have q := Rat.mul_le_mul_of_nonneg_right width (Rat.le_of_lt n0)
    change 104*θ*K≤1 at width
    change (104*θ*K)*N≤1*N at q
    rw [Rat.one_mul] at q
    change N≤K*(u*B*p^2) at upper
    grind only
  have room : ((64*oddRadius (hostOrder b):Nat):Rat)+ξ<u*p^2*((2*b:Nat):Rat) := by
    simp only [Rat.natCast_mul,Rat.natCast_ofNat]
    have d0 := Rat.mul_pos (Rat.mul_pos
      (show 0<u from by change 0<U.sevenFree b; have a:=U.beforeFree_pos large;have h:=G.1;grind only)
      (U.armNominal large).b0) (Rat.pow_pos P.1 (n:=2))
    change 0<u*B*p^2 at d0
    grind only
  exact R.short_guards (Rat.le_of_lt P.1) P.2 u0 stock room

end BHPT.PathCase.StageG.CPanel
