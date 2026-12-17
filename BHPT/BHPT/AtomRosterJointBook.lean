module
public import BHPT.AtomRosterJointRepair

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Binary Coins Nibble
variable {v g : Nat}

/-- One book of continuous laws for the same actual pin bank
and all source roles, including the common normalized host law. -/
structure RosterJointBook (H : List (HubPlacement v g)) (n A : Nat) (δ M : Rat) (P : LoadProfile v) where
  pin : RosterDensity H n A δ M
  law : Option (Fin v)→SignedJointLaw v
  residual : Fin v→Fin v→Rat
  allowed : Option (Fin v)→Fin v→Bool
  coherent : ∀ x,(law (some x)).first=pin.O x
  normal_all : ∀ y,allowed none y=true
  noisy : ∀ src y,allowed src y=false→y∈pin.exceptional
  marginals : ∀ src y,allowed src y=true→
    δ≤(law src).first y ∧ (law src).first y≤2-δ ∧
    δ≤(law src).second y ∧ (law src).second y≤2-δ
  entries : ∀ src x y,allowed src x=true→allowed src y=true→δ≤(law src).joint (x,y)
  jointSize : ∀ src x y,Box ((law src).joint (x,y)) M
  symm : ∀ src x y,residual x y=P.stock/2*((law src).joint (x,y)+(law src).joint (y,x))
  exact_residual : ∀ x y,residual x y=1-(P.load x*pin.O x y+P.load y*pin.O y x)/2
  reserve : ∀ x y, δ≤residual x y ∧ residual x y≤1

namespace RosterJointBook

variable {H : List (HubPlacement v g)} {n A : Nat} {δ M : Rat} {P : LoadProfile v}

def cutLaw (B : RosterJointBook H n A δ M P) (v0 : 0<v) (δ0 : 0<δ) (δ1 : δ≤1) (M1 : 1≤M)
    (src : Option (Fin v)) : EdgeLaw v :=
  if normal : ∀ y,B.allowed src y=true then
    (B.law src).asEdgeLaw δ δ0 (fun x y => B.entries src x y (normal x) (normal y))
  else (B.law src).filledLaw (B.allowed src) v0 δ M δ0
    ((B.law src).filled_bounds (B.allowed src) δ M δ1 M1
      (fun x y hx hy => ⟨B.entries src x y hx hy,(B.jointSize src x y).2⟩))

theorem cut_law_all (B : RosterJointBook H n A δ M P) (v0 : 0<v) (δ0 : 0<δ) (δ1 : δ≤1) (M1 : 1≤M)
    (src : Option (Fin v)) (good : ∀ y,B.allowed src y=true) :
    (B.cutLaw v0 δ0 δ1 M1 src).first=(B.law src).first ∧
      (B.cutLaw v0 δ0 δ1 M1 src).second=(B.law src).second ∧
      (B.cutLaw v0 δ0 δ1 M1 src).joint=(B.law src).joint := by
  rw [cutLaw,dite_eq_left good]; exact ⟨rfl,rfl,rfl⟩

theorem regular_pin_matches (B : RosterJointBook H n A δ M P) (v0 : 0<v)
    (δ0 : 0<δ) (δ1 : δ≤1) (M1 : 1≤M) (x : Fin v) (good : ∀ y,B.allowed (some x) y=true) :
    (B.cutLaw v0 δ0 δ1 M1 (some x)).first=B.pin.O x :=
  (B.cut_law_all v0 δ0 δ1 M1 _ good).1.trans (B.coherent x)

theorem cut_law_profile_l1 (B : RosterJointBook H n A δ M P) (v0 : 0<v)
    (δ0 : 0<δ) (δ1 : δ≤1) (M1 : 1≤M) (x : Fin v)
    (small : SignedJointLaw.fillError (B.allowed (some x)) M≤1/4) :
    let e := SignedJointLaw.fillError (B.allowed (some x)) M
    anchorSum (fun y => ((B.cutLaw v0 δ0 δ1 M1 (some x)).first y-B.pin.O x y).abs)≤
      (v:Rat)*(2*(e+2*e*M))+(anchorReject (B.allowed (some x)):Rat)*(3*M) := by
  have M0 : 0≤M := by grind
  let good := B.allowed (some x)
  let e := SignedJointLaw.fillError good M
  have e0 : 0≤e := SignedJointLaw.fill_error_nonneg M0
  by_cases h : ∀ y,good y=true
  · have eq := B.regular_pin_matches v0 δ0 δ1 M1 x h
    simp only [eq,Rat.sub_self,Rat.abs_zero,anchorSum,rat_sum_const,Rat.mul_zero]
    exact Rat.add_nonneg (Rat.mul_nonneg Rat.natCast_nonneg
      (Rat.mul_nonneg (by decide) (Rat.add_nonneg e0 (Rat.mul_nonneg (Rat.mul_nonneg (by decide) e0) M0))))
      (Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg (by decide) M0))
  · rw [←B.coherent x]
    unfold cutLaw
    rw [dite_eq_right h]
    exact ((B.law (some x)).filled_first_distortion good v0 δ M δ0 M0
      ((B.law (some x)).filled_bounds good δ M δ1 M1
        (fun a z ha hz => ⟨B.entries (some x) a z ha hz,(B.jointSize (some x) a z).2⟩))
      (B.jointSize (some x)) small).2.2

theorem exceptional_partner_count (B : RosterJointBook H n A δ M P) (src : Option (Fin v)) :
    anchorReject (B.allowed src)≤A := by
  have q : (List.finRange v).filter (fun x => !(B.allowed src x)) ⊆ B.pin.exceptional := by
    intro y p
    exact B.noisy src y (by simpa only [Bool.not_eq_true'] using (List.mem_filter.mp p).2)
  exact Nat.le_trans (List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _) q) B.pin.exceptional_bound

end RosterJointBook

end BHPT.AtomPrep.PinMerge
