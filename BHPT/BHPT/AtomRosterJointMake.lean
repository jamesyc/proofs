module
public import BHPT.AtomRosterJointBook

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Binary Coins Nibble
variable {v g : Nat}

private theorem reciprocal_roster_le {a b : Rat} (a0 : 0<a) (ab : a≤b) : b⁻¹≤a⁻¹ := by
  have b0 : 0<b := by grind
  apply Rat.le_of_mul_le_mul_right _ b0
  rw [Rat.inv_mul_cancel b (Rat.ne_of_gt b0)]
  have d := Rat.mul_le_mul_of_nonneg_left ab (Rat.le_of_lt (Rat.inv_pos.mpr a0))
  rwa [Rat.inv_mul_cancel a (Rat.ne_of_gt a0)] at d

private theorem reciprocal_half_roster {a b : Rat} (a0 : 0<a) (ab : a/2≤b) : b⁻¹≤2/a := by
  have h : 0<a/2 := Rat.mul_pos a0 (Rat.inv_pos.mpr (by decide))
  have p := reciprocal_roster_le h ab
  have v : (a/2)⁻¹=2/a := by
    rw [Rat.div_def,Rat.inv_mul_rev,Rat.inv_inv,Rat.div_def]
  rwa [v] at p

theorem OverJointGeometry.global_joint_bound {P : LoadProfile v} {Z b w err θ}
    (G : OverJointGeometry P Z b w err θ) (v0 : 0<v) (θ0 : 0<θ)
    (a : Rat) (a0 : 0≤a) (a1 : a≤1) (src : Option (Fin v)) (x y : Fin v) :
    Box ((SignedJointLaw.over P a (hubLawDen P b src)).joint (x,y)) (1+16/θ) := by
  let d := hubLawDen P b src
  have dmin := G.den_bounds src
  have θh : 0<θ/2 := Rat.mul_pos θ0 (Rat.inv_pos.mpr (by decide))
  have non : 0≤w := by have h := G.wmin; grind
  have range j : 0≤P.load j ∧ P.load j≤2 := ⟨Rat.le_trans non (G.all j).1,(G.all j).2.2⟩
  have mean := profile_mean_between P v0 0 2 range
  have dx := range x
  have dy := range y
  have den0 : 0<d := by change θ/2≤d ∧ d≤2 at dmin; have t := dmin.1; grind
  have p0 : 0<P.stock := by have t := G.stock; grind
  have c0 := Rat.le_of_lt (Rat.inv_pos.mpr θ0)
  have db : Box d⁻¹ (2/θ) :=
    ⟨by have n := Rat.le_of_lt (Rat.inv_pos.mpr den0); have q := Rat.mul_nonneg (by decide : (0:Rat)≤2) c0; grind,
      reciprocal_half_roster θ0 dmin.1⟩
  have sb : Box P.stock⁻¹ (1/θ) := by
    refine ⟨?_,?_⟩
    · have n := Rat.le_of_lt (Rat.inv_pos.mpr p0)
      simp only [Rat.div_def,Rat.one_mul]
      grind
    · simpa only [Rat.div_def,Rat.one_mul] using reciprocal_roster_le θ0 G.stock
  have aB : Box a 1 := ⟨by grind,a1⟩
  have saB : Box (1-a) 1 := ⟨by grind,by grind⟩
  have diff : Box (P.load y-P.load x) 2 := ⟨by grind,by grind⟩
  have meanDiff : Box (P.mean-P.load y) 2 := ⟨by grind,by grind⟩
  have bnd := ((show Box 1 (1:Rat) from ⟨by decide,Rat.le_refl⟩).add ((aB.mul diff).mul db)).add ((saB.mul meanDiff).mul sb)
  have e : 1+1*2*(2/θ)+1*2*(1/θ)≤1+16/θ := by
    simp only [Rat.div_def,Rat.one_mul]
    have q := Rat.mul_le_mul_of_nonneg_right (show (6:Rat)≤16 by decide) c0
    grind
  rw [SignedJointLaw.over_joint]
  exact bnd.weaken e

theorem roster_residual_interval {H : List (HubPlacement v g)} {n A : Nat} {δ M : Rat}
    (v0 : 0<v) (n0 : 0<n) (S : RosterDensity H n A δ M) (r : Fin v→Fin v→Rat)
    (law : ∀ x y,r x y=1-((rosterLoadProfile H n v0).load x*S.O x y+
      (rosterLoadProfile H n v0).load y*S.O y x)/2) :
    ∀ x y,δ≤r x y := by
  intro x y
  let P := rosterLoadProfile H n v0
  have nPos := Rat.natCast_pos.mpr n0
  have i := Rat.le_of_lt (Rat.inv_pos.mpr nPos)
  have c := Rat.mul_inv_cancel (n:Rat) (Rat.ne_of_gt nPos)
  have u := S.residual x y
  rw [←roster_normalized_host_scale H n v0 n0 x,←roster_normalized_host_scale H n v0 n0 y] at u
  have m := Rat.mul_le_mul_of_nonneg_right u i
  rw [law]
  change δ≤1-(P.load x*S.O x y+P.load y*S.O y x)/2
  have z := Rat.mul_le_mul_of_nonneg_right (show
    P.load x*S.O x y+P.load y*S.O y x≤2*(1-δ) by grind)
    (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<2)))
  have b := Rat.mul_inv_cancel (2:Rat) (by decide)
  simp only [Rat.div_def]
  grind

theorem theta_alpha_scalar (θ α : Rat) (θ0 : 0<θ) (θ1 : θ≤1) (α0 : 0<α) (αθ : α≤θ/4) :
    (0<θ*α/2 ∧ θ*α/2≤α/2 ∧ θ*α/2≤θ*α) ∧ α≤1/4 ∧ (2:Rat)≤1+16/θ := by
  have ti := Rat.le_of_lt (Rat.inv_pos.mpr θ0)
  have tp := Rat.mul_inv_cancel θ (Rat.ne_of_gt θ0)
  have h := Rat.mul_le_mul_of_nonneg_right θ1 (Rat.le_of_lt α0)
  rw [Rat.one_mul] at h
  have c := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<2)))
  have d := Rat.mul_le_mul_of_nonneg_right θ1 ti
  rw [tp,Rat.one_mul] at d
  have e := Rat.mul_le_mul_of_nonneg_right θ1 (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<4)))
  rw [Rat.one_mul] at e
  have f : α≤1/4 := by
    simp only [Rat.div_def,Rat.one_mul] at αθ ⊢
    exact Rat.le_trans αθ e
  refine ⟨⟨Rat.mul_pos (Rat.mul_pos θ0 α0) (Rat.inv_pos.mpr (by decide)),c,?_⟩,f,?_⟩
  · have q0 := Rat.mul_nonneg (Rat.le_of_lt θ0) (Rat.le_of_lt α0)
    have q1 : (2:Rat)⁻¹≤1 := by decide +kernel
    simpa only [Rat.div_def,Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left q1 q0
  · have r := Rat.mul_le_mul_of_nonneg_left d (by decide : (0:Rat)≤16)
    simp only [Rat.div_def]
    grind

def RosterJointBook.RegularSources {H : List (HubPlacement v g)} {n a : Nat}
    {b M : Rat} {P : LoadProfile v} (B : RosterJointBook H n a b M P) : Prop :=
  ∀ x,x∉B.pin.exceptional→∀ y,B.allowed (some x) y=true

theorem below_regular_sources (H : List (HubPlacement v g)) (n A : Nat) (v0 : 0<v) (n0 : 0<n)
    (θ α : Rat) (θ0 : 0<θ) (θ1 : θ≤1) (α0 : 0<α) (αθ : α≤θ/4)
    (mass : ((H.map HubPlacement.pins).sum:Rat)≤(1-θ)*(n:Rat)*(v:Rat))
    (cap : ∀ x,hostPinLoad H x≤n) :
    ∃ B : RosterJointBook H n A (θ*α/2) (1+16/θ) (rosterLoadProfile H n v0),B.RegularSources := by
  let P := rosterLoadProfile H n v0
  let a := 1-α
  let M := 1+16/θ
  let δ := θ*α/2
  have scalar := theta_alpha_scalar θ α θ0 θ1 α0 αθ
  obtain ⟨⟨δ0,δα,δθ⟩,aQ,Mtwo⟩ := scalar
  have α1 : α≤1 := Rat.le_trans aQ (by decide +kernel)
  have au : α≤a := by
    change α≤1-α
    have q := Rat.mul_le_mul_of_nonneg_left aQ (show (0:Rat)≤2 by decide)
    have m : (2:Rat)*(1/4)=1/2 := by decide +kernel
    rw [m] at q
    have t : (1:Rat)/2≤1 := by decide +kernel
    grind
  have a0 : 0≤a := Rat.le_trans (Rat.le_of_lt α0) au
  have ap : α≤1-a := by dsimp only [a]; grind
  obtain ⟨N,S,Ph⟩ := below_roster_density H n v0 n0 θ a α θ0 θ1 α0 au ap mass cap
  have S0 : θ≤P.stock := roster_profile_stock_floor H n v0 n0 θ mass
  have p0 : 0<P.stock := by grind
  have τ0 := roster_normalized_mean_nonneg H n v0 n0
  have ps1 : P.stock≤1 := by unfold P LoadProfile.stock; grind
  have load (y : Fin v) : 0≤P.load y ∧ P.load y≤1 := by
    have u := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (cap y))
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr n0)))
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr n0))] at u
    exact ⟨roster_normalized_load_nonneg H n v0 n0 y,u⟩
  have Jp x y := below_joint_lower P a α p0 ps1 (Rat.le_of_lt α0) a0 au ap load x y
  let O := belowPinDensity P a
  let Q := SignedJointLaw.below P a
  let R := belowResidual P a
  let Pins : RosterDensity H n A δ M := ⟨O,[],Nat.zero_le _,N,fun x y _ =>
    ⟨Rat.le_trans δθ (S x y).1,Rat.le_trans (S x y).2 (by dsimp only [δ]; grind)⟩,fun x y =>
    ⟨by have h := (S x y).1; change -M≤O x y; have t : 0≤θ*α := Rat.le_of_lt (Rat.mul_pos θ0 α0); grind,
      Rat.le_trans (S x y).2 (by have t : 0≤θ*α := Rat.le_of_lt (Rat.mul_pos θ0 α0); grind)⟩,
    fun x y => Rat.le_trans (Ph x y) (Rat.mul_le_mul_of_nonneg_left (by dsimp only [δ]; grind)
      (Rat.mul_nonneg (by decide) Rat.natCast_nonneg))⟩
  have rex : ∀ x y,R x y=1-(P.load x*Pins.O x y+P.load y*Pins.O y x)/2 := fun _ _ => rfl
  refine ⟨⟨Pins,fun _ => Q,R,fun _ _ => true,fun _ => rfl,fun _ => rfl,
    fun _ _ h => False.elim (Bool.noConfusion h),?_,?_,?_,?_,rex,?_⟩,fun _ _ _ => rfl⟩
  · intro _ y _
    have f := (S y y)
    have c : α/P.stock≤1/4 := by
      apply Rat.le_of_mul_le_mul_right _ p0
      rw [Rat.div_mul_cancel (Rat.ne_of_gt p0)]
      have x := Rat.mul_le_mul_of_nonneg_right S0 (by decide +kernel : (0:Rat)≤1/4)
      simp only [Rat.div_def] at αθ ⊢
      grind
    have c0 := Rat.mul_nonneg (Rat.le_of_lt α0) (Rat.le_of_lt (Rat.inv_pos.mpr p0))
    have t := load y
    have τ1 : P.mean≤1 := by unfold LoadProfile.stock at S0; grind
    have hi := Rat.mul_le_mul_of_nonneg_left (show P.load y-P.mean≤1 by grind) c0
    have lo := Rat.mul_le_mul_of_nonneg_left (show -1≤P.load y-P.mean by grind) c0
    change δ≤O y y ∧ O y y≤2-δ ∧ δ≤Q.second y ∧ Q.second y≤2-δ
    have eq : Q.second y=1-(α/P.stock)*(P.load y-P.mean) := by
      simp only [Q,SignedJointLaw.below,SignedJointLaw.affine,affineVal,LoadProfile.dev,a,Rat.div_def]
      grind
    rw [eq]
    exact ⟨Rat.le_trans δθ f.1,by dsimp only [δ]; grind,by dsimp only [δ] at *; grind,
      by dsimp only [δ] at *; grind⟩
  · intro _ x y _ _
    change δ≤Q.joint (x,y)
    rw [SignedJointLaw.below_joint P a (Rat.ne_of_gt p0)]
    exact Rat.le_trans (Rat.le_trans δα (by grind)) (Jp x y)
  · intro _ x y
    change Box (Q.joint (x,y)) M
    rw [SignedJointLaw.below_joint P a (Rat.ne_of_gt p0)]
    have i := Rat.le_of_lt (Rat.inv_pos.mpr p0)
    have t := load x
    have u := load y
    have a1 : a≤1 := by dsimp only [a]; grind
    have m := reciprocal_roster_le θ0 S0
    have zl : 0≤1-a*P.load x := by
      have h := Rat.mul_le_mul_of_nonneg_left t.2 a0
      rw [Rat.mul_one] at h
      grind
    have h1 := Rat.mul_le_mul_of_nonneg_left u.2 a0
    rw [Rat.mul_one] at h1
    have h2 : (1-a*P.load x)*(1-P.load y)≤1 := by
      have p := Rat.mul_nonneg a0 t.1
      have e := Rat.mul_le_mul_of_nonneg_left (show 1-P.load y≤1 by grind) zl
      rw [Rat.mul_one] at e
      grind
    have h3 := Rat.mul_le_mul_of_nonneg_right h2 i
    rw [Rat.one_mul] at h3
    have q : P.stock⁻¹≤16/θ := by
      have b := Rat.mul_le_mul_of_nonneg_right (show (1:Rat)≤16 by decide) (Rat.le_of_lt (Rat.inv_pos.mpr θ0))
      simpa only [Rat.one_mul,Rat.div_def] using Rat.le_trans m (by simpa only [Rat.one_mul] using b)
    unfold belowJoint
    simp only [Rat.div_def] at h3 q ⊢
    exact ⟨by have t := Jp x y; change -M≤belowJoint P a x y; dsimp only [M,Rat.div_def]; grind,
      by dsimp only [M,Rat.div_def]; grind⟩
  · intro _ x y
    exact (SignedJointLaw.below_symmetry P a (Rat.ne_of_gt p0) x y).symm
  · intro x y
    have h := roster_residual_interval v0 n0 Pins R rex x y
    have pos := Rat.add_nonneg (Rat.mul_nonneg (load x).1 (Rat.le_trans (Rat.le_of_lt δ0)
      (Pins.site_range x y (by simp [Pins])).1)) (Rat.mul_nonneg (load y).1 (Rat.le_trans (Rat.le_of_lt δ0)
      (Pins.site_range y x (by simp [Pins])).1))
    have b := Rat.mul_nonneg pos (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<2)))
    exact ⟨h,by rw [rex]; simp only [Rat.div_def]; grind⟩

theorem below_joint_book (H : List (HubPlacement v g)) (n A : Nat) (v0 : 0<v) (n0 : 0<n)
    (θ α : Rat) (θ0 : 0<θ) (θ1 : θ≤1) (α0 : 0<α) (αθ : α≤θ/4)
    (mass : ((H.map HubPlacement.pins).sum:Rat)≤(1-θ)*(n:Rat)*(v:Rat))
    (cap : ∀ x,hostPinLoad H x≤n) :
    Nonempty (RosterJointBook H n A (θ*α/2) (1+16/θ) (rosterLoadProfile H n v0)) := by
  obtain ⟨B, _⟩ := below_regular_sources H n A v0 n0 θ α θ0 θ1 α0 αθ mass cap
  exact ⟨B⟩

end BHPT.AtomPrep.PinMerge
