module
public import BHPT.AtomRosterBelowDensity

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g : Nat}

def overPinDensity (P : LoadProfile v) (α : Rat) (x y : Fin v) : Rat :=
  1+(1-α)*(P.mean-P.load y)*(P.load x)⁻¹

theorem over_pin_density_mean (P : LoadProfile v) (α : Rat) (x : Fin v) :
    anchorSum (overPinDensity P α x)=(v:Rat) := by
  have e : overPinDensity P α x=affineVal P 1 (-(1-α)*(P.load x)⁻¹) := by
    funext y
    unfold overPinDensity affineVal LoadProfile.dev
    grind
  rw [e,anchorSum,affine_sum,Rat.mul_one]

theorem profile_mean_between (P : LoadProfile v) (v0 : 0<v) (lo hi : Rat)
    (range : ∀ x,lo≤P.load x ∧ P.load x≤hi) : lo≤P.mean ∧ P.mean≤hi := by
  have a := rat_sum_map_le (List.finRange v) (fun _ => lo) P.load (fun x _ => (range x).1)
  have b := rat_sum_map_le (List.finRange v) P.load (fun _ => hi) (fun x _ => (range x).2)
  rw [rat_sum_const,List.length_finRange,P.mean_exact] at a b
  have p := Rat.natCast_pos.mpr v0
  exact ⟨Rat.le_of_mul_le_mul_left a p,Rat.le_of_mul_le_mul_left b p⟩

theorem over_pin_site_range (P : LoadProfile v) (α η : Rat) (x y : Fin v)
    (α0 : 0<α) (α1 : α≤1) (pos : 0<P.load x)
    (fallback : -(P.load x+η)≤P.mean-P.load y ∧ P.mean-P.load y≤P.load x)
    (extra : η≤(α/2)*P.load x) :
    α/2≤overPinDensity P α x y ∧ overPinDensity P α x y≤2-α/2 := by
  let d := P.load x
  let a := 1-α
  let Z := (P.mean-P.load y)*d⁻¹
  have b := Rat.inv_pos.mpr pos
  have p := Rat.mul_inv_cancel d (Rat.ne_of_gt pos)
  have w := Rat.mul_le_mul_of_nonneg_right fallback.1 (Rat.le_of_lt b)
  have u := Rat.mul_le_mul_of_nonneg_right fallback.2 (Rat.le_of_lt b)
  have z := Rat.mul_le_mul_of_nonneg_right extra (Rat.le_of_lt b)
  change -(d+η)*d⁻¹≤Z at w
  change Z≤d*d⁻¹ at u
  change η*d⁻¹≤(α/2)*d*d⁻¹ at z
  rw [Rat.neg_mul,Rat.add_mul,p] at w
  rw [Rat.mul_assoc,p,Rat.mul_one] at z
  have z₁ : -(1+α/2)≤Z := by grind
  have z₂ : Z≤1 := by grind
  have a0 : 0≤a := by dsimp [a]; grind
  have a1 : a≤1 := by dsimp [a]; grind
  have f := Rat.mul_le_mul_of_nonneg_left z₁ a0
  have g := Rat.mul_le_mul_of_nonneg_left z₂ a0
  have h := Rat.mul_le_mul_of_nonneg_right a1 (show 0≤α/2 by grind)
  have formula : overPinDensity P α x y=1+a*Z := by
    unfold overPinDensity a Z d
    rw [Rat.mul_assoc]
  rw [formula]
  dsimp only [a] at f g h ⊢
  exact ⟨by grind,by grind⟩

theorem over_pin_residual (P : LoadProfile v) (α : Rat) (x y : Fin v)
    (xp : 0<P.load x) (yp : 0<P.load y) :
    1-(P.load x*overPinDensity P α x y+P.load y*overPinDensity P α y x)/2=
      overResidual P (1-α) x y := by
  have a := Rat.mul_inv_cancel _ (Rat.ne_of_gt xp)
  have b := Rat.mul_inv_cancel _ (Rat.ne_of_gt yp)
  have c := Rat.mul_inv_cancel (2:Rat) (by decide)
  unfold overPinDensity overResidual LoadProfile.stock
  simp only [Rat.div_def]
  grind

/-- In the overloaded case the last actual insertion gives the two
ranges used in the continuous law. Exceptional hosts matter in the
site-density lower bound, but the signed residual identity is exact
everywhere. No global nonnegative joint law at discarded pairs is
assumed here. -/
theorem over_roster_density (H : List (HubPlacement v g)) (n : Nat) (v0 : 0<v) (n0 : 0<n)
    (θ α : Rat) (θ0 : 0<θ) (θ1 : θ≤1) (α0 : 0<α) (αθ : α≤θ/4)
    (mass : ((H.map HubPlacement.pins).sum:Rat)≤(1-θ)*(n:Rat)*(v:Rat))
    (cap : ∀ x,hostPinLoad H x≤2*n) (x : Fin v)
    (S : LastHubInsertion H x n) (over : n<hostPinLoad H x)
    (maximal : ∀ y,hostPinLoad H y≤hostPinLoad H x)
    (A : Nat) (vA : A≤v) (small : S.exceptional.length≤A)
    (margin : 2*(A:Rat)*(v:Rat)⁻¹≤(α/2)*(θ/2)) :
    let O := overPinDensity (rosterLoadProfile H n v0) α
    (∀ y,anchorSum (O y)=(v:Rat)) ∧
    (∀ y z,¬(y∈S.exceptional ∧ z∈S.exceptional)→α/2≤O y z ∧ O y z≤2-α/2) ∧
    (∀ y z,O y z*(hostPinLoad H y:Rat)+O z y*(hostPinLoad H z:Rat)≤
      2*(n:Rat)*(1-α/2)) ∧ (∀ y z,Box (O y z) (1+4/θ)) := by
  let P := rosterLoadProfile H n v0
  let f := (n:Rat)⁻¹
  let b := f*(hostPinLoad S.prior x:Rat)
  let w := f*(S.last.pins:Rat)
  let η := 2*(A:Rat)*(v:Rat)⁻¹
  have f0 : 0<f := Rat.inv_pos.mpr (Rat.natCast_pos.mpr n0)
  have η0 : 0≤η := Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))
  have α1 : α≤1 := by grind
  have stock : θ≤P.stock := roster_profile_stock_floor H n v0 n0 θ mass
  have τ0 : 0≤P.mean := roster_normalized_mean_nonneg H n v0 n0
  have τ1 : P.mean≤1-θ := by unfold LoadProfile.stock at stock; grind
  have bτ : b≤P.mean+η := S.normalized_prior_upper A vA small (cap x) v0 n0
  obtain ⟨wn,whole,regular⟩ := S.final_range over maximal
  have wb : w≤b := Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr wn) (Rat.le_of_lt f0)
  have nInv := Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr n0))
  have maxEq : P.load x=b+w := by
    change f*(hostPinLoad H x:Rat)=_
    rw [S.loadExact,Rat.natCast_add,Rat.mul_add]
  have maxOver : 1<b+w := by
    have a := Rat.mul_lt_mul_of_pos_left (Rat.natCast_lt_natCast.mpr over) f0
    change f*(n:Rat)<P.load x at a
    rwa [nInv,maxEq] at a
  have full (y : Fin v) : w≤P.load y ∧ P.load y≤b+w := by
    obtain ⟨l,h⟩ := whole y
    have h' := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr h) (Rat.le_of_lt f0)
    rw [Rat.natCast_add,Rat.mul_add] at h'
    exact ⟨Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr l) (Rat.le_of_lt f0),h'⟩
  have good (y : Fin v) (e : y∉S.exceptional) : b≤P.load y :=
    Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (regular y e)) (Rat.le_of_lt f0)
  have meanBounds := profile_mean_between P v0 w (b+w) full
  have inv2 : 0≤(2:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (by decide))
  have eθ : η≤θ/2 := by
    have h := Rat.mul_le_mul_of_nonneg_right (show α/2≤1 by grind)
      (Rat.mul_nonneg (Rat.le_of_lt θ0) inv2)
    rw [Rat.one_mul] at h
    exact Rat.le_trans margin h
  have hw : θ/2≤w := by grind
  have dPos (y : Fin v) : 0<P.load y := by
    have p := Rat.mul_pos θ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<2))
    have l := (full y).1
    grind
  have extra (y : Fin v) : η≤α/2*P.load y :=
    Rat.le_trans margin (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hw (full y).1)
      (Rat.mul_nonneg (Rat.le_of_lt α0) inv2))
  have upper (i : Fin v) : P.load i≤2 := by
    have p := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (cap i))
      (Rat.le_of_lt f0)
    rw [Rat.natCast_mul,Rat.natCast_ofNat] at p
    change f*(hostPinLoad H i:Rat)≤2
    grind
  refine ⟨over_pin_density_mean P α,?_,?_,?_⟩
  · intro y z legal
    have ar := full z
    have diff : -(P.load y+η)≤P.mean-P.load z ∧ P.mean-P.load z≤P.load y := by
      by_cases yReg : y∉S.exceptional
      · have dd := good y yReg
        exact ⟨by have h := meanBounds.1; have j := ar.2; grind,by have h := meanBounds.2; have j := ar.1; grind⟩
      · have p : y∈S.exceptional := by
          by_cases q : y∈S.exceptional
          · exact q
          · exact False.elim (yReg q)
        have zz := good z (fun h => legal ⟨p,h⟩)
        have yy := (full y).1
        exact ⟨by have h := ar.2; grind,by have h := meanBounds.2; grind⟩
    exact over_pin_site_range P α η y z α0 α1 (dPos y) diff (extra y)
  · intro y z
    have q := Rat.mul_le_mul_of_nonneg_left
      (show -2≤P.mean-(P.load y+P.load z)/2 by have a := upper y; have b := upper z; grind)
      (Rat.le_of_lt α0)
    have res : α/2≤overResidual P (1-α) y z := by
      unfold overResidual
      grind
    exact physical_credit_of_normalized_residual H n v0 n0 (overPinDensity P α) y z (α/2)
      (by rw [over_pin_residual P α y z (dPos y) (dPos z)]; exact res)

  · intro y z
    let d := P.load y
    let a := 1-α
    let q := a/d
    have d0 : 0<d := dPos y
    have a0 : 0≤a := by dsimp [a]; grind
    have a1 : a≤1 := by dsimp [a]; grind
    have q0 : 0≤q := Rat.mul_nonneg a0 (Rat.le_of_lt (Rat.inv_pos.mpr d0))
    have r0 : 0≤2/θ := Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr θ0))
    have dx : θ/2≤d := Rat.le_trans hw (full y).1
    have pp := Rat.mul_le_mul_of_nonneg_left dx r0
    have c := Rat.mul_inv_cancel θ (Rat.ne_of_gt θ0)
    have f := Rat.mul_inv_cancel (2:Rat) (by decide)
    have e : (2/θ)*(θ/2)=1 := by simp only [Rat.div_def]; grind
    rw [e] at pp
    have qq : q≤2/θ := by
      apply Rat.le_of_mul_le_mul_right _ d0
      unfold q
      rw [Rat.div_mul_cancel (Rat.ne_of_gt d0)]
      exact Rat.le_trans a1 pp
    have Z : Box (P.mean-P.load z) 2 := by
      have b := upper z
      have p := roster_normalized_load_nonneg H n v0 n0 z
      change 0≤P.load z at p
      exact ⟨by grind,by grind⟩
    have b := (show Box (1:Rat) 1 from ⟨by decide,Rat.le_refl⟩).add
      ((show Box q (2/θ) from ⟨by grind,qq⟩).mul Z)
    have eq : overPinDensity P α y z=1+q*(P.mean-P.load z) := by
      unfold overPinDensity q a d
      simp only [Rat.div_def]
      grind
    rw [eq]
    have w : (2/θ)*2=4/θ := by simp only [Rat.div_def]; grind
    rwa [w] at b

end BHPT.AtomPrep.PinMerge
