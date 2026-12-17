module
public import BHPT.SolStageTerminalSourceGeometry
public import BHPT.PhysicalLeafCutoff

@[expose] public section

namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion TerminalMoments SmallMenu PinSample
variable {g n c : Nat} {F : Family g} (c0 : 0<c)

local notation "A" => primaryFloor c
local notation "M" => primaryMax c
local notation "κ" => prepKappa c
local notation "χ" => prepChi c
local notation "α" => prepAmp c
local notation "γ" => prepGamma c c0
local notation "W" => prepWidth c0
local notation "K" => prepAtoms c0
local notation "a" => prepLeafMin c
local notation "ε" => prepEps c0
local notation "ζ" => prepZeta c0
local notation "τ" => prepTau c0
local notation "π" => prepDraw c0 (prepAtoms c0)
local notation "ρ" => prepFloor c ε
local notation "H" => prepCoeff W K
local notation "ticket" => (ρ⁻¹*(ρ⁻¹*α))

/-- Entire host-independent terminal supplement to prepHostCutoff. -/
def prepTerminalGeometryCutoff : Nat :=
  max (14*2^(2*primaryBits τ)) (max
    (bulkGuardCutoff (16*H^2) 20 (2^(2*primaryBits τ):Nat) (terminalWidthTick γ κ χ M ticket))
    (max (bulkGuardCutoff (5*(6*H)^2) 20 M ζ) (prepTerminal c c0).cutoff))

private theorem schedule_fields_congr {x y q r : Rat}
    (hx : x=y) (hq : q=r)
    (x0 : 0<x) (x1 : x≤1) (q0 : 0<q)
    (y0 : 0<y) (y1 : y≤1) (r0 : 0<r) :
    (Leaf.terminalSchedule x q x0 x1 q0).cutoff=(Leaf.terminalSchedule y r y0 y1 r0).cutoff ∧
    (Leaf.terminalSchedule x q x0 x1 q0).epsilon=(Leaf.terminalSchedule y r y0 y1 r0).epsilon ∧
    (Leaf.terminalSchedule x q x0 x1 q0).near=(Leaf.terminalSchedule y r y0 y1 r0).near := by
  subst y
  subst r
  exact ⟨rfl,rfl,rfl⟩

private theorem inv_anti {x y : Rat} (x0 : 0<x) (p : x≤y) : y⁻¹≤x⁻¹ := by
  have yp : 0<y := by grind only
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos x0 yp)
  have canY := Rat.inv_mul_cancel y (Rat.ne_of_gt yp)
  have canX := Rat.inv_mul_cancel x (Rat.ne_of_gt x0)
  grind only

variable (S : Stage F (prepAtoms c0) (prepWidth c0) 1 (hostOrder n))
    (X : S.uncut.Scaffold (hostOrder n)) (crop : S.Crops) {R : (S.result crop).Expansion}
    {J : TipBook R X n} {C : SColorScale} {B : X.SourceDegreeBank J.book C}
    (T : TipBook.Tape J B.bank C) {Z : PocketMerge}

set_option quotPrecheck false
local notation "leafPos" => (prep_star_ranges (original_ranges c0)).1
local notation "supply" => S.SourceTape X crop (J:=J) (B:=B) T Z c π ε ζ
local notation "ActualStar" => TipPlan.floor a C.δ C.κ J.M
local notation "ActualKappa" => C.κ/20
local notation "leafStarPos" =>
  TipPlan.floor_pos leafPos C.δ0 C.κ0 (show 0<J.M by have m := J.m1;grind only)
local notation "actualSchedule" => Leaf.terminalSchedule ActualStar ActualKappa leafStarPos
  (TipPlan.floor_le_one («a»:=a) (δ:=C.δ) (pad:=C.κ) J.m1)
  (Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20)))

private theorem actual_schedule_values (Y : supply) :
    (actualSchedule).cutoff=(prepTerminal c c0).cutoff ∧
    (actualSchedule).epsilon=(prepTerminal c c0).epsilon ∧
    (actualSchedule).near=(prepTerminal c c0).near := by
  have st : ActualStar=prepStar c := by
    rw [Y.prices.delta,Y.prices.kappa,Y.upper]
    rfl
  have κq : ActualKappa=κ/20 := by rw [Y.prices.kappa]
  have P := original_ranges c0
  exact schedule_fields_congr st κq leafStarPos
    (TipPlan.floor_le_one («a»:=a) (δ:=C.δ) (pad:=C.κ) J.m1)
    (Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20)))
    (prep_star_ranges P).2.2.1 (prep_star_ranges P).2.2.2.1
    (Rat.mul_pos P.k0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20)))

theorem prep_terminal_cutoff_eq (Y : supply) :
    S.terminalGeometryCutoff crop X (J:=J) (C:=C) α (H₀:=H) (j₁:=10) («H»:=H) (j:=10) («τ»:=τ)
      leafPos γ = prepTerminalGeometryCutoff c0 := by
  have vals := actual_schedule_values c0 S X crop T Y
  unfold terminalGeometryCutoff prepTerminalGeometryCutoff
  simp only [Y.prices.floor,Y.prices.kappa,Y.prices.rho,Y.prices.zeta,Y.upper,vals.1]

/-- Assemble deterministic TerminalFixed constants using the canonical
colors and precisions already chosen before sampling. -/
theorem prep_terminal_fixed (Y : supply) :
    S.TerminalFixed crop X (J:=J) (C:=C) α π (c₀:=prepMeter c0) (β:=γ) («τ»:=τ) leafPos γ := by
  have q := original_ranges c0
  have f := prep_first c0
  obtain ⟨g0,g1,diag,eps,near⟩ := prep_gamma_budget c0
  obtain ⟨t0,t32,t1,depth,norm,pin,cost⟩ := prep_tolerance c0
  have vals := actual_schedule_values c0 S X crop T Y
  have truth := prep_star_ranges q
  have stock : A≤C.stock := Rat.le_trans Y.prices.leaf C.leaf_le
  have anti := inv_anti q.stock stock
  have bound := Rat.mul_le_mul_of_nonneg_left anti
    (Rat.mul_nonneg (by decide : (0:Rat)≤2) (Rat.le_of_lt C.ε0))
  have MB := Rat.mul_le_mul_of_nonneg_left bound (Rat.le_of_lt q.m0)
  have qbias : M*(2*C.ε*C.stock⁻¹)≤γ/32 := Rat.le_trans MB (by rw [Y.prices.eps]; exact f.bias)
  have bias0 : 0≤2*C.ε*C.stock⁻¹ := Rat.mul_nonneg
    (Rat.mul_nonneg (by decide) (Rat.le_of_lt C.ε0))
    (Rat.le_of_lt (Rat.inv_pos.mpr (show 0<C.stock by have p := q.stock; grind only)))
  have bias : 2*C.ε*C.stock⁻¹≤γ/32 := by
    have u := Rat.mul_le_mul_of_nonneg_right q.m1 bias0
    exact Rat.le_trans (by simpa only [Rat.one_mul] using u) qbias
  have star : ActualStar=prepStar c := by rw [Y.prices.delta,Y.prices.kappa,Y.upper];rfl
  refine ⟨g0,g1,t0,t32,depth,?_,?_,Rat.le_refl,bias,?_,?_,?_,?_,?_,?_,?_⟩
  · rwa [Y.prices.marks]
  · rw [Y.prices.eps]; exact f.credit
  · rw [Y.upper]
    exact Rat.le_trans qbias (by grind only)
  · rwa [Y.prices.floor]
  · rw [star,Y.b,Y.prices.rho]
    have r := Rat.mul_le_mul_of_nonneg_right Y.prices.leaf (Rat.le_of_lt q.b0)
    have s := Rat.mul_le_mul_of_nonneg_right r (Rat.le_of_lt q.x0)
    exact Rat.le_trans diag (Rat.mul_le_mul_of_nonneg_right s
      (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<3))))
  · rw [Y.prices.rho]
    exact (prep_draw («K»:=K) c0).2.2.2.2.2.2
  · rw [star,Y.prices.rho]
    exact truth.2.2.2.2.2
  · rw [vals.2.1]
    exact eps
  · rw [vals.2.2]
    exact near

/-- Terminal budgets from the one original source tape at the fixed
canonical geometry cutoff. -/
theorem prep_terminal_geometry (Y : supply) (h0 : prepTerminalGeometryCutoff c0≤hostOrder n) :
    S.TerminalGeometry crop X (J:=J) (C:=C) Z.steps X.bound.radius
      (2*hubQuota W K (hostOrder n)) (prepMask W K (hostOrder n)) α Z.reach π
      (H₀:=H) (j₁:=10) (c₀:=prepMeter c0) (β:=γ) («τ»:=τ) leafPos γ := by
  have c := prep_terminal_fixed c0 S X crop T Y
  have a0 := Rat.le_trans (by decide : (0:Rat)≤1) (original_ranges c0).amp
  have ρ0 : 0<C.ρ := by rw [Y.prices.rho]; exact (original_ranges c0).x0
  have big := prep_terminal_cutoff_eq c0 S X crop T Y
  exact S.terminal_geometry_of_source_frame X crop leafPos Y.toSourceFrame Y.a c a0 ρ0
    (big.symm ▸ h0)

end BHPT.AtomPrep.Decomp.Stage
