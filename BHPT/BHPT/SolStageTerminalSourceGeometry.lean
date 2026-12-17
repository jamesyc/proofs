module
public import BHPT.SolStageTerminalFinite
public import BHPT.PhysicalSourceFrame

@[expose] public section

namespace BHPT.AtomPrep.Decomp.Stage
open PinMerge PinColor Coins Nibble AtomDecomposition TerminalMoments
variable {g n K w l : Nat} {F : Family g}
    (S : Stage F K w l (hostOrder n)) (X : S.uncut.Scaffold (hostOrder n)) (crop : S.Crops)
    {R : (S.result crop).Expansion} {J : TipBook R X n} {C : SColorScale}
    {Z : PocketMerge} {π γ α δ β τ a : Rat} {c₀ : Nat} (a0 : 0<a)

local notation "deg" => (2*hubQuota w K (hostOrder n))
local notation "cap" => (prepMask w K (hostOrder n))
local notation "size" => (prepCoeff w K)

/-- The canonical SourceFrame pays every finite terminal geometric limb
at one explicitly named cutoff and with fixed exponent 10. -/
theorem terminal_geometry_of_source_frame
    (source : S.SourceFrame X Z π)
    (Ja : J.a=admissionLimit deg)
    (F₀ : S.TerminalFixed crop X (J:=J) (C:=C) α δ (c₀:=c₀) (β:=β) (τ:=τ) a0 γ)
    (aα : 0≤α) (ρ0 : 0<C.ρ)
    (large : S.terminalGeometryCutoff crop X (J:=J) (C:=C) α
      (H₀:=size) (j₁:=10) (H:=size) (j:=10) (τ:=τ) a0 γ≤hostOrder n) :
    S.TerminalGeometry crop X (J:=J) (C:=C) Z.steps X.bound.radius deg cap α Z.reach δ
      (H₀:=size) (j₁:=10) (c₀:=c₀) (β:=β) (τ:=τ) a0 γ := by
  have gs : GuardScale (hostOrder n) w K deg cap J.a X.columnCap X.bound.radius
      (size*((hostOrder n).log2.log2+1)^10) := Ja.symm ▸ source.guard
  have rad : (4*(Z.steps*(Z.reach+1))+2)+(4*(Z.steps*(Z.reach+1))+2)≤X.bound.radius := by
    rw [source.radius]
    exact Nat.le_refl _
  exact S.terminal_geometry_from_cutoff crop X (J:=J) (C:=C) Z.steps X.bound.radius deg cap α
    Z.reach δ a0 γ F₀ aα ρ0 source.degree.symm rad gs large

/-- Tight rail input at the same fixed exponent as the matching cutoff. -/
theorem terminal_bulk_sizes_of_source_frame (source : S.SourceFrame X Z π) :
    BulkSizes (hostOrder n) size 10 deg (cap+2*(deg+1)^X.bound.radius) X.bound.radius 0 0 :=
  ⟨source.guard.degree,Nat.add_le_add_right source.guard.mask _,source.guard.rad,
    Nat.zero_le _,source.guard.pos⟩

end BHPT.AtomPrep.Decomp.Stage
