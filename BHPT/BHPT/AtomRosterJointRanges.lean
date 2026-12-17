module
public import BHPT.AtomRosterJointGeometry

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble
variable {v g : Nat}

theorem over_affine_slope (P : LoadProfile v) (d θ α : Rat) (d0 : 0<d) (cap : d≤2)
    (stock : θ≤P.stock) (θ0 : 0<θ) (θ1 : θ≤1) (_α0 : 0≤α) (αcap : α≤θ/4) :
    0≤(1-α)/d-α/P.stock ∧ α/P.stock≤1/4 := by
  have ps : 0<P.stock := by grind
  have ratio : α/P.stock≤1/4 := by
    apply Rat.le_of_mul_le_mul_right _ ps
    rw [Rat.div_mul_cancel (Rat.ne_of_gt ps)]
    simp only [Rat.div_def] at αcap ⊢
    have t := Rat.mul_le_mul_of_nonneg_right stock (Rat.le_of_lt (Rat.inv_pos.mpr (by decide +kernel : (0:Rat)<4)))
    grind
  have a : (1:Rat)/4≤(1-α)/d := by
    apply Rat.le_of_mul_le_mul_right _ d0
    rw [Rat.div_mul_cancel (Rat.ne_of_gt d0)]
    have ac : α≤1/4 := by
      have t := Rat.mul_le_mul_of_nonneg_right θ1 (Rat.le_of_lt (Rat.inv_pos.mpr (by decide +kernel : (0:Rat)<4)))
      simp only [Rat.div_def,Rat.one_mul] at αcap t ⊢
      grind
    have h := Rat.mul_le_mul_of_nonneg_left cap (show 0≤(1:Rat)/4 by decide +kernel)
    have k : (1:Rat)/4*2=1/2 := by decide +kernel
    rw [k] at h
    grind
  exact ⟨by grind,ratio⟩

theorem OverJointGeometry.joint_positive {P : LoadProfile v} {Z b w err θ}
    (G : OverJointGeometry P Z b w err θ) (v0 : 0<v) (θ0 : 0<θ) (θ1 : θ≤1)
    (α : Rat) (α0 : 0<α) (αcap : α≤θ/4) (errCap : err≤θ/2)
    (src : Option (Fin v)) (x y : Fin v) (xok : hubLawAllowed Z src x) (yok : hubLawAllowed Z src y) :
    α/2≤(SignedJointLaw.over P (1-α) (hubLawDen P b src)).joint (x,y) := by
  let d := hubLawDen P b src
  have dr := G.den_bounds src
  have θh : 0<θ/2 := Rat.mul_pos θ0 (Rat.inv_pos.mpr (by decide +kernel))
  have d0 : 0<d := by change θ/2≤d ∧ d≤2 at dr; have s := dr.1; grind
  have ps : 0<P.stock := by have p := G.stock; grind
  have a0 : 0≤1-α := by
    have ac := Rat.mul_le_mul_of_nonneg_right θ1 (Rat.le_of_lt (Rat.inv_pos.mpr (by decide +kernel : (0:Rat)<4)))
    simp only [Rat.div_def,Rat.one_mul] at αcap ac ⊢
    have k : (4:Rat)⁻¹≤1 := by decide +kernel
    grind
  have slope := over_affine_slope P d θ α d0 dr.2 G.stock θ0 θ1 (Rat.le_of_lt α0) αcap
  have sl : 0≤(1-α)/d-(1-(1-α))/P.stock := by
    rw [show (1:Rat)-(1-α)=α by grind]
    exact slope.1
  obtain ⟨l,lmean,window⟩ := G.windows v0 src
  have low := over_joint_lower_with_omission P (1-α) d l err d0 a0 (by grind) ps sl lmean
    x y (window x xok).2 (window y yok).1
  have er : err/P.stock≤1/2 := by
    apply Rat.le_of_mul_le_mul_right _ ps
    rw [Rat.div_mul_cancel (Rat.ne_of_gt ps)]
    have m := Rat.mul_le_mul_of_nonneg_right G.stock (Rat.le_of_lt (Rat.inv_pos.mpr (by decide +kernel : (0:Rat)<2)))
    simp only [Rat.div_def] at errCap ⊢
    grind
  have p := Rat.mul_le_mul_of_nonneg_left er (Rat.le_of_lt α0)
  rw [SignedJointLaw.over_joint]
  simp only [show (1:Rat)-(1-α)=α by grind,Rat.div_def] at low p ⊢
  grind

theorem OverJointGeometry.marginal_ranges {P : LoadProfile v} {Z b w err θ}
    (G : OverJointGeometry P Z b w err θ) (v0 : 0<v) (θ0 : 0<θ) (θ1 : θ≤1)
    (α : Rat) (α0 : 0<α) (αcap : α≤θ/4) (errCap : err≤(α/2)*(θ/2))
    (src : Option (Fin v)) (x : Fin v) (ok : hubLawAllowed Z src x) :
    let Q := SignedJointLaw.over P (1-α) (hubLawDen P b src)
    (α/2≤Q.first x ∧ Q.first x≤2-α/2) ∧ (α/2≤Q.second x ∧ Q.second x≤2-α/2) := by
  let d := hubLawDen P b src
  let z := (P.mean-P.load x)/d
  let a := 1-α
  let β := a-α*d/P.stock
  have D := G.den_bounds src
  have θh : 0<θ/2 := Rat.mul_pos θ0 (Rat.inv_pos.mpr (by decide +kernel))
  have d0 : 0<d := by change θ/2≤d ∧ d≤2 at D; have t := D.1; grind
  have dI := Rat.le_of_lt (Rat.inv_pos.mpr d0)
  have dC := Rat.mul_inv_cancel d (Rat.ne_of_gt d0)
  have ps : 0<P.stock := by have t := G.stock; grind
  have pI := Rat.le_of_lt (Rat.inv_pos.mpr ps)
  have ah : α≤1/4 := by
    have e := Rat.mul_le_mul_of_nonneg_right θ1 (Rat.le_of_lt (Rat.inv_pos.mpr (by decide +kernel : (0:Rat)<4)))
    simp only [Rat.div_def,Rat.one_mul] at αcap e ⊢
    grind
  have a0 : 0≤a := (Rat.le_iff_sub_nonneg _ _).mp (Rat.le_trans ah (by decide +kernel))
  have a1 : a≤1 := by dsimp only [a]; grind
  have h := OverJointGeometry.offset G v0 src x ok
  have B := Rat.mul_le_mul_of_nonneg_left D.1 (Rat.le_of_lt (Rat.mul_pos α0 (Rat.inv_pos.mpr (by decide +kernel : (0:Rat)<2))))
  have ep : err≤(α/2)*d := Rat.le_trans errCap B
  have q := Rat.mul_le_mul_of_nonneg_right ep dI
  simp only [Rat.mul_assoc,dC,Rat.mul_one] at q
  have hu := Rat.mul_le_mul_of_nonneg_right h.2 dI
  have hl := Rat.mul_le_mul_of_nonneg_right h.1 dI
  change -(d+err)*d⁻¹≤(P.mean-P.load x)*d⁻¹ at hl
  change (P.mean-P.load x)*d⁻¹≤d*d⁻¹ at hu
  rw [Rat.neg_mul,Rat.add_mul,dC] at hl
  rw [dC] at hu
  have zl : -(1+α/2)≤z := by
    change -(1+α/2)≤(P.mean-P.load x)*d⁻¹
    grind
  have zu : z≤1 := hu
  have sl := (over_affine_slope P d θ α d0 D.2 G.stock θ0 θ1 (Rat.le_of_lt α0) αcap).1
  have sign : 0≤β := by
    have e := Rat.mul_le_mul_of_nonneg_right sl (Rat.le_of_lt d0)
    simp only [Rat.div_def] at e ⊢
    dsimp only [β,a]
    grind
  have small : β≤a := by
    have n := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt α0) (Rat.le_of_lt d0)) pI
    change a-α*d*P.stock⁻¹≤a
    grind
  have eq₁ : (SignedJointLaw.over P a d).first x=1+a*z := by
    rw [SignedJointLaw.over_first_formula]
    simp only [z,Rat.div_def,Rat.mul_assoc]
  have eq₂ : (SignedJointLaw.over P a d).second x=1+β*(-z) := by
    rw [SignedJointLaw.over_second_formula,show 1-a=α by dsimp only [a]; grind]
    simp only [β,z,Rat.div_def]
    grind
  have u1 := Rat.mul_le_mul_of_nonneg_left zl a0
  have u2 := Rat.mul_le_mul_of_nonneg_left zu a0
  have v1 := Rat.mul_le_mul_of_nonneg_left (Rat.neg_le_neg zu) sign
  have v2 := Rat.mul_le_mul_of_nonneg_left (Rat.neg_le_neg zl) sign
  have a2 := Rat.mul_le_mul_of_nonneg_right a1 (Rat.le_of_lt (Rat.mul_pos α0 (Rat.inv_pos.mpr (by decide +kernel : (0:Rat)<2))))
  have ss := Rat.mul_le_mul_of_nonneg_right small (show 0≤1+α/2 by grind)
  change (α/2≤(SignedJointLaw.over P a d).first x ∧ (SignedJointLaw.over P a d).first x≤2-α/2) ∧
    (α/2≤(SignedJointLaw.over P a d).second x ∧ (SignedJointLaw.over P a d).second x≤2-α/2)
  rw [eq₁,eq₂]
  exact ⟨⟨by dsimp only [a] at u1 a2; grind,by dsimp only [a] at u2; grind⟩,
    ⟨by dsimp only [a] at small; grind,by dsimp only [a] at ss a2; grind⟩⟩

end BHPT.AtomPrep.PinMerge
