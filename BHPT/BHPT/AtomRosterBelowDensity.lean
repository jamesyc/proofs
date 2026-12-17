module
public import BHPT.AtomRosterLoadProfile
public import BHPT.AtomRosterPinOdd

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g : Nat}

theorem roster_normalized_load_nonneg (H : List (HubPlacement v g)) (n : Nat)
    (v0 : 0<v) (n0 : 0<n) (x : Fin v) : 0≤(rosterLoadProfile H n v0).load x :=
  Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr n0))) Rat.natCast_nonneg

theorem roster_normalized_mean_nonneg (H : List (HubPlacement v g)) (n : Nat)
    (v0 : 0<v) (n0 : 0<n) : 0≤(rosterLoadProfile H n v0).mean :=
  Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))
    (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr n0))) Rat.natCast_nonneg)

theorem roster_normalized_host_scale (H : List (HubPlacement v g)) (n : Nat)
    (v0 : 0<v) (n0 : 0<n) (x : Fin v) :
    (rosterLoadProfile H n v0).load x*(n:Rat)=(hostPinLoad H x:Rat) := by
  change (n:Rat)⁻¹*(hostPinLoad H x:Rat)*(n:Rat)=_
  calc
    _ = (hostPinLoad H x:Rat)*((n:Rat)*(n:Rat)⁻¹) := by grind
    _ = _ := by rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr n0)),Rat.mul_one]

theorem physical_credit_of_normalized_residual (H : List (HubPlacement v g)) (n : Nat)
    (v0 : 0<v) (n0 : 0<n) (O : Fin v→Fin v→Rat) (x y : Fin v) (γ : Rat)
    (res : γ≤1-((rosterLoadProfile H n v0).load x*O x y+
      (rosterLoadProfile H n v0).load y*O y x)/2) :
    O x y*(hostPinLoad H x:Rat)+O y x*(hostPinLoad H y:Rat)≤2*(n:Rat)*(1-γ) := by
  let P := rosterLoadProfile H n v0
  let X := P.load x*O x y+P.load y*O y x
  have r : γ≤1-X/2 := res
  have k := Rat.mul_le_mul_of_nonneg_right (show X/2≤1-γ by grind) (show (0:Rat)≤2 by decide)
  rw [Rat.div_mul_cancel (show (2:Rat)≠0 by decide)] at k
  have z := Rat.mul_le_mul_of_nonneg_right k (Rat.natCast_nonneg (a := n))
  have a := roster_normalized_host_scale H n v0 n0 x
  have b := roster_normalized_host_scale H n v0 n0 y
  rw [←a,←b]
  change O x y*(P.load x*(n:Rat))+O y x*(P.load y*(n:Rat))≤_
  dsimp only [X] at z
  grind

def belowPinDensity (P : LoadProfile v) (a : Rat) (_x z : Fin v) : Rat := affineVal P 1 (-a) z

theorem below_density_range (P : LoadProfile v) (a α : Rat) (a0 : 0≤a) (aA : a≤1-α)
    (mean : 0≤P.mean ∧ P.mean≤1) (loads : ∀ x,0≤P.load x ∧ P.load x≤1) (x y : Fin v) :
    α≤belowPinDensity P a x y ∧ belowPinDensity P a x y≤2-α := by
  have p := loads y
  have u := Rat.mul_le_mul_of_nonneg_left (show P.load y-P.mean≤1 by grind) a0
  have l := Rat.mul_le_mul_of_nonneg_left (show -1≤P.load y-P.mean by grind) a0
  unfold belowPinDensity affineVal LoadProfile.dev
  exact ⟨by grind,by grind⟩

/-- The safe case of the actual continuous pin construction. The
mass and host cap are those of the greedy roster, not an externally
provided load profile. The physical residual bound is the paper's
signed symmetrization and holds before deleting any actual guards. -/
theorem below_roster_density (H : List (HubPlacement v g)) (n : Nat) (v0 : 0<v)
    (n0 : 0<n) (θ a α : Rat) (θ0 : 0<θ) (θ1 : θ≤1) (α0 : 0<α)
    (αa : α≤a) (αA : α≤1-a)
    (mass : ((H.map HubPlacement.pins).sum:Rat)≤(1-θ)*(n:Rat)*(v:Rat))
    (cap : ∀ x,hostPinLoad H x≤n) :
    let O := belowPinDensity (rosterLoadProfile H n v0) a
    (∀ x,anchorSum (O x)=(v:Rat)) ∧
    (∀ x y,θ*α≤O x y ∧ O x y≤2-θ*α) ∧
    (∀ x y,O x y*(hostPinLoad H x:Rat)+O y x*(hostPinLoad H y:Rat)≤
      2*(n:Rat)*(1-θ*α)) := by
  let P := rosterLoadProfile H n v0
  have a0 : 0≤a := by grind
  have stock := roster_profile_stock_floor H n v0 n0 θ mass
  change θ≤P.stock at stock
  have τ0 := roster_normalized_mean_nonneg H n v0 n0
  change 0≤P.mean at τ0
  have s0 : 0<P.stock := by grind
  have τ1 : P.mean≤1 := by unfold LoadProfile.stock at stock; grind
  have s1 : P.stock≤1 := by unfold LoadProfile.stock; grind
  have loads (x : Fin v) : 0≤P.load x ∧ P.load x≤1 := by
    refine ⟨roster_normalized_load_nonneg H n v0 n0 x,?_⟩
    have aux := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (cap x))
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr n0)))
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr n0))] at aux
    exact aux
  have δε : θ*α≤α := by
    simpa only [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right θ1 (Rat.le_of_lt α0)
  refine ⟨fun x => ?_,fun x y => ?_,fun x y => ?_⟩
  · change ((List.finRange v).map (affineVal P 1 (-a))).sum=(v:Rat)
    rw [affine_sum,Rat.mul_one]
  · obtain ⟨l,u⟩ := below_density_range P a α a0 (by grind) ⟨τ0,τ1⟩ loads x y
    exact ⟨Rat.le_trans δε l,Rat.le_trans u (by grind)⟩
  · have l := below_joint_lower P a α s0 s1 (Rat.le_of_lt α0) a0 αa αA loads x y
    have u := below_joint_lower P a α s0 s1 (Rat.le_of_lt α0) a0 αa αA loads y x
    have b := Rat.mul_le_mul_of_nonneg_left (rat_add_le l u)
      (Rat.mul_nonneg (Rat.le_of_lt s0) (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<2))))
    have c := Rat.mul_le_mul_of_nonneg_right stock (Rat.le_of_lt α0)
    have d := Rat.mul_inv_cancel (2:Rat) (show (2:Rat)≠0 by decide)
    have r : θ*α≤belowResidual P a x y := by
      rw [below_residual_symm P a (Rat.ne_of_gt s0)]
      simp only [Rat.div_def] at b ⊢
      grind
    exact physical_credit_of_normalized_residual H n v0 n0 (belowPinDensity P a) x y (θ*α) r

end BHPT.AtomPrep.PinMerge
