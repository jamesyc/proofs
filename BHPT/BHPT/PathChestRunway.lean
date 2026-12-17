module
public import BHPT.PathChestPanel

@[expose] public section

/-! Simultaneous setup from literal stage F counts. The SAME
orientation drives the guest-filtered counts, fixed absorber,
nested graph, crossing vacancies and all fractional triangles. -/
namespace BHPT.PathCase.Engine
open Vacancy
variable {b j u P Q r H a m k R t : Nat}
  {C : Chest b j} {p ρ : Rat} {δ : Role → Rat}

structure Runway (C : Chest b j) (a m t k : Nat) (p ρ : Rat) (δ : Role → Rat)
    (A : Direction b) (I O V : List (Fin b))
    (B T : ArcStock b) (IO OI : Sheets b) (U : Pages b) (W : Volume b) : Prop where
  frame : C.Frame A
  marks : GuestOrder (full C A) C p δ (t:Rat)⁻¹
  initial : Regular (full C A) (List.finRange b) (List.finRange b) p (t:Rat)⁻¹
  nested : Vortex (full C A) a (max m (bottomOrder a t)) t p (List.finRange b) I O V B T
  ready : Panel ⟨T,I,O,p,ρ⟩ k t IO OI U W

theorem launch (M : MaskCounts C u P Q r H) (rSmall : r ≤ b)
    (pairs : SidePairs C H r) (hp : 0 ≤ p ∧ p ≤ 1) (kp : 0 < k)
    (thick : 1 ≤ k*p) (base : RawLinks C p t) (guest : MixedLinks C p δ t)
    (ratio : 4*(2*k^8) ≤ a) (pos : 0 < m)
    (cap : precision k R ≤ t) (rho : ((R+3:Nat):Rat)*ρ > 1) (save : 2*ρ ≤ 1)
    (prec : cyclicPrecision u (2*t) ≤ H)
    (big : startCut u a m t k ≤ b) :
    ∃ A I O V B T IO OI U W, Runway C a m t k p ρ δ A I O V B T IO OI U W := by
  have h := precision_basic cap
  obtain ⟨A,f,l,I,O,V,B,T,g⟩ :=
    orient_and_reserve M rSmall pairs hp kp thick base ratio (by omega) prec big
  have z : 1 ≤ k^8 := Nat.pow_pos kp
  obtain ⟨IO,OI,U,W,w⟩ := first_panel g (by omega) (by omega) cap hp thick rho save
  exact ⟨A,I,O,V,B,T,IO,OI,U,W,f,mixed_density f guest h.1 (Nat.le_refl _) l,
    released_density f base h.1 (Nat.le_refl _) l,g,w⟩

end BHPT.PathCase.Engine
