module
public import BHPT.AtomRosterJointFill

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble
variable {v g : Nat}

structure OverJointGeometry (P : LoadProfile v) (Z : List (Fin v)) (b w err θ : Rat) : Prop where
  stock : θ≤P.stock
  wmin : θ/2≤w
  bmin : w≤b
  bmax : b≤2
  err0 : 0≤err
  drift : b≤P.mean+err
  all : ∀ y,w≤P.load y ∧ P.load y≤b+w ∧ P.load y≤2
  regular : ∀ y,y∉Z→b≤P.load y

def hubLawDen (P : LoadProfile v) (b : Rat) (src : Option (Fin v)) : Rat :=
  src.elim b P.load

def hubLawAllowed (Z : List (Fin v)) (src : Option (Fin v)) (y : Fin v) : Prop :=
  src.elim True (fun x => x∉Z ∨ y∉Z)

instance (Z : List (Fin v)) (src : Option (Fin v)) (y : Fin v) : Decidable (hubLawAllowed Z src y) := by
  cases src
  · exact isTrue trivial
  · exact inferInstanceAs (Decidable (_ ∉ Z ∨ y ∉ Z))

theorem OverJointGeometry.den_bounds {P : LoadProfile v} {Z b w err θ}
    (G : OverJointGeometry P Z b w err θ) (src : Option (Fin v)) :
    θ/2≤hubLawDen P b src ∧ hubLawDen P b src≤2 := by
  cases src
  · exact ⟨Rat.le_trans G.wmin G.bmin,G.bmax⟩
  · rename_i x
    exact ⟨Rat.le_trans G.wmin (G.all x).1,(G.all x).2.2⟩

theorem OverJointGeometry.windows {P : LoadProfile v} {Z b w err θ}
    (G : OverJointGeometry P Z b w err θ) (v0 : 0<v) (src : Option (Fin v)) :
    ∃ l,l≤P.mean+err ∧ ∀ x,hubLawAllowed Z src x→ l≤P.load x ∧ P.load x≤l+hubLawDen P b src := by
  have m := profile_mean_between P v0 w (b+w) (fun x => ⟨(G.all x).1,(G.all x).2.1⟩)
  have e0 := G.err0
  cases src with
  | none =>
    refine ⟨w,by have x := m.1; grind,?_⟩
    intro x _
    exact ⟨(G.all x).1,by change P.load x≤w+b; have q := (G.all x).2.1; grind⟩
  | some u =>
    by_cases h : u∈Z
    · refine ⟨b,G.drift,?_⟩
      intro x live
      have x' : x∉Z := live.resolve_left (fun nh => nh h)
      have a := G.regular x x'
      have b' := (G.all x).2.1
      have d := (G.all u).1
      exact ⟨a,by change P.load x≤b+P.load u; grind⟩
    · refine ⟨w,by have a := m.1; grind,?_⟩
      intro x _
      have b' := (G.all x).2.1
      have d := G.regular u h
      exact ⟨(G.all x).1,by change P.load x≤w+P.load u; grind⟩

theorem OverJointGeometry.offset {P : LoadProfile v} {Z b w err θ}
    (G : OverJointGeometry P Z b w err θ) (v0 : 0<v) (src : Option (Fin v)) (x : Fin v)
    (live : hubLawAllowed Z src x) :
    -(hubLawDen P b src+err)≤P.mean-P.load x ∧ P.mean-P.load x≤hubLawDen P b src := by
  have m := profile_mean_between P v0 w (b+w) (fun x => ⟨(G.all x).1,(G.all x).2.1⟩)
  have e0 := G.err0
  have a := G.all x
  have f := G.drift
  unfold hubLawDen
  cases src with
  | none => exact ⟨by have t := m.1; grind,by have t := m.2; grind⟩
  | some u =>
    by_cases h : u∈Z
    · have x' : x∉Z := live.resolve_left (fun nh => nh h)
      have t := G.regular x x'
      have d := (G.all u).1
      exact ⟨by grind,by have t' := m.2; grind⟩
    · have d := G.regular u h
      exact ⟨by have t := m.1; grind,by have t := m.2; grind⟩

/-- The full actual overloaded least-load history supplies the
two intervals for permitted names. In particular the rare
lower-end host rule is measured, not declared uniform. -/
theorem actual_over_geometry (H : List (HubPlacement v g)) (n : Nat) (v0 : 0<v) (n0 : 0<n)
    (θ : Rat) (θ0 : 0<θ) (_θ1 : θ≤1)
    (mass : ((H.map HubPlacement.pins).sum:Rat)≤(1-θ)*(n:Rat)*(v:Rat))
    (cap : ∀ x,hostPinLoad H x≤2*n) (x : Fin v) (S : LastHubInsertion H x n)
    (over : n<hostPinLoad H x) (maximal : ∀ y,hostPinLoad H y≤hostPinLoad H x)
    (A : Nat) (vA : A≤v) (small : S.exceptional.length≤A)
    (margin : 2*(A:Rat)*(v:Rat)⁻¹≤θ/2) :
    OverJointGeometry (rosterLoadProfile H n v0) S.exceptional
      ((n:Rat)⁻¹*(hostPinLoad S.prior x:Rat)) ((n:Rat)⁻¹*(S.last.pins:Rat)) (2*(A:Rat)*(v:Rat)⁻¹) θ := by
  let P := rosterLoadProfile H n v0
  let f := (n:Rat)⁻¹
  let b := f*(hostPinLoad S.prior x:Rat)
  let w := f*(S.last.pins:Rat)
  let η := 2*(A:Rat)*(v:Rat)⁻¹
  have f0 := Rat.inv_pos.mpr (Rat.natCast_pos.mpr n0)
  have η0 : 0≤η := Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))
  have stock : θ≤P.stock := roster_profile_stock_floor H n v0 n0 θ mass
  have τ1 : P.mean≤1-θ := by unfold LoadProfile.stock at stock; grind
  have bτ : b≤P.mean+η := S.normalized_prior_upper A vA small (cap x) v0 n0
  obtain ⟨wn,full,good⟩ := S.final_range over maximal
  have wb : w≤b := Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr wn) (Rat.le_of_lt f0)
  have i := Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr n0))
  have maxEq : P.load x=b+w := by
    change f*(hostPinLoad H x:Rat)=_
    rw [S.loadExact,Rat.natCast_add,Rat.mul_add]
  have maxOver : 1<b+w := by
    have a := Rat.mul_lt_mul_of_pos_left (Rat.natCast_lt_natCast.mpr over) f0
    change f*(n:Rat)<P.load x at a
    rwa [i,maxEq] at a
  have upper (j : Fin v) : P.load j≤2 := by
    have p := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (cap j)) (Rat.le_of_lt f0)
    rw [Rat.natCast_mul,Rat.natCast_ofNat] at p
    change f*(hostPinLoad H j:Rat)≤2
    grind
  have hw : θ/2≤w := by grind
  have bm : b≤2 := by have up := upper x; rw [maxEq] at up; grind
  refine ⟨stock,hw,wb,bm,η0,bτ,fun j => ?_,fun j m => ?_⟩
  · obtain ⟨l,u⟩ := full j
    have hi := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr u) (Rat.le_of_lt f0)
    rw [Rat.natCast_add,Rat.mul_add] at hi
    exact ⟨Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr l) (Rat.le_of_lt f0),hi,upper j⟩
  · exact Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (good j m)) (Rat.le_of_lt f0)

end BHPT.AtomPrep.PinMerge
