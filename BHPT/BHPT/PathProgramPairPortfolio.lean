module
public import BHPT.PathCaseAPairColorUnion
public import BHPT.PathProgramHostDegree
public import BHPT.PathProgramPriorPinLibrary
public import BHPT.PathCaseAOriginalMark
public import BHPT.PathProgramWideColumns

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage Coins Nibble PathCase StageG PinMerge PinColor TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot
variable {g n c d h w K k l b : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c) (stock : hostBudget n≤162*c*bareStock F P)
    (cut : pathFillCutoff w K c≤hostOrder n) (fine : pathTiltSeed c≤h)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (prices : PathPrices U n a ζ G) (l0 : 1≤l) (lv : 16≤(hostOrder n).log2)
local notation "N" => (hostOrder n)
local notation "r" => A.X.bound.radius
local notation "D₀" => (2*hubQuota w K N)
local notation "Seat" => (A.working c0 cut s stock fine)
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)
local notation "C₀" => (2+(PColorTargets.anchorFloor G)⁻¹)
local notation "L" => (A.priorPinLibrary s c0 stock cut fine B T prices)
local notation "crop" => (A.S.trim A.C A.high A.ok)
local notation "mark" => (A.S.pathPreMark A.C A.high A.ok A.R)
local notation "α" => (pathAmp c)
local notation "Λ" => (primaryMax c+primaryMin c/2)
local notation "ρ" => G.jointFloor
local notation "preGround" => (A.X.scaffoldPalette.ground A.X.hub r)
local notation "Offer" => (A.offer c0 B T)
local notation "width" => (pathSamplerPrice w K c b N a)

include c0 in
private theorem pair_H_one : 1≤Λ := by
  have f := (primary_floor_ranges c0).2.2.2.2
  have e := f.1
  have t := f.2.2
  grind only

include c0 in
private theorem pair_kappa_pos : 0<prepKappa c := by
  have p := (primary_floor_ranges c0).2.2.2.2.1
  have t : 0<(2:Rat)⁻¹ := Rat.inv_pos.mpr (by decide)
  exact Rat.mul_pos (Rat.mul_pos p t) t

include c0 stock cut fine s in
theorem prior_pair_seat_rate0 : 0≤(Seat).p := by
  change 0≤EdgeLaw.Envelope.rate N (prepKappa c) Λ
  exact EdgeLaw.Envelope.rate0 (Nat.succ_pos _) (pair_kappa_pos c0) (pair_H_one c0)

set_option quotPrecheck false
local notation "Amp0" => (Rat.le_trans (by decide : (0:Rat)≤1) (amp c).1)
local notation "Law0" => (Rat.mul_nonneg (by decide : (0:Rat)≤2)
  (Rat.le_trans (by decide : (0:Rat)≤1) (pair_H_one c0)))
local notation "κ0" => (Rat.le_of_lt (pair_kappa_pos c0))

/-- The exact no-selection physical probes, including both
orientations, the reserved original links, and marked interior load. -/
noncomputable def priorPhysicalPairColumns : List (BulkColumn N g 5) :=
  A.X.pathObservedPairColumns crop Seat preGround SColorScale.ink (A.priorPaint B T)
    (A.priorSnapshot B T c0) (T.ink_supply A.Z.steps B.scale preGround) G.joint_floor.1
    (A.S.costed A.C A.high A.ok l0) (A.S.uncut_costed l0) (crop).recrop Amp0 (A.rate c0 cut s stock fine)
    Offer D₀ A.frame.low D₀ A.incidence (A.prior_geometry s l0 lv).2.1 (Nat.succ_pos _)
    (A.deck.batch.orders s) Law0 (fun i y z=>(A.working_caps c0 cut s stock fine i).joint y z)
    (prior_floor_small c0 prices) mark κ0 (A.prior_pair_seat_rate0 s c0 stock cut fine)
    (A.working_caps c0 cut s stock fine)

/-- The four extra ordinary-column families use one physical color
tape and are fixed before the old or fresh pins are selected. -/
noncomputable def priorPairPortfolio : List (BulkColumn N g 5) :=
  A.priorPhysicalPairColumns s c0 stock cut fine B T prices l0 lv ++
    (L).columns K Offer ++ A.priorHostDegreeColumns s c0 B T ++ A.priorWideTariffColumns s l0 c0 B T

local notation "Pairs" => (A.priorPhysicalPairColumns s c0 stock cut fine B T prices l0 lv)
local notation "Portfolio" => (A.priorPairPortfolio s c0 stock cut fine B T prices l0 lv)

theorem prior_pair_portfolio_members :
    Pairs⊆Portfolio ∧ (L).columns K Offer⊆Portfolio ∧ A.priorHostDegreeColumns s c0 B T⊆Portfolio := by
  exact ⟨fun x m=>List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ m)),
    fun x m=>List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ m)),
    fun x m=>List.mem_append_left _ (List.mem_append_right _ m)⟩

theorem prior_wide_tariff_portfolio_members :
    A.priorWideTariffColumns s l0 c0 B T⊆Portfolio :=
  fun _ m=>List.mem_append_right _ m

private theorem prior_pair_poly_size {v K h p l d q : Nat} (v20 : 20≤v)
    (hubs : h≤v^3) (pairs : p≤Edge.capacity v*8+v*h+v^2)
    (libr : l≤v^(3*K+8)) (deg : d≤v) (wide : q≤v) : p+l+d+q≤v^(3*K+13) := by
  have cap : Edge.capacity v≤v^2 := by
    have t := Edge.twice_capacity v
    have z := Nat.mul_le_mul_left v (Nat.sub_le v 1)
    rw [Nat.pow_two]
    omega
  have hh := Nat.mul_le_mul_left v hubs
  rw [←Nat.pow_succ'] at hh
  change v*h≤v^4 at hh
  let j := 3*K+12
  have pos : 0<v := by omega
  have Q₂ := Nat.pow_le_pow_right pos (show 2≤j by dsimp [j];omega)
  have Q₄ := Nat.pow_le_pow_right pos (show 4≤j by dsimp [j];omega)
  have Q₁ := Nat.pow_le_pow_right pos (show 1≤j by dsimp [j];omega)
  rw [Nat.pow_one] at Q₁
  have Qp := Nat.pow_le_pow_right pos (show 3*K+8≤j by dsimp [j];omega)
  rw [show 3*K+13=j+1 by rfl,Nat.pow_succ']
  apply Nat.le_trans (show _≤13*v^j by omega)
  exact Nat.mul_le_mul_right _ (by omega)

set_option maxHeartbeats 1000000 in
theorem prior_physical_pair_static (a0 : 0<a)
    (bc : (2*N:Nat)*pathPrimaryCap N (2*Λ) C₀ ρ≤(width:Rat))
    (bo : ((2*(D₀+1):Nat):Rat)*(α*((D₀:Nat):Rat)*ρ⁻¹)≤(width:Rat))
    (bg : ((2*A.X.gateWidth:Nat):Rat)*(24*gateCost C₀ α ρ)≤(width:Rat))
    (bl : ((D₀:Nat):Rat)*(PColorTargets.anchorFloor G)⁻¹≤(width:Rat))
    (bi : 2*(2*α^2+4)*(ρ⁻¹*ρ⁻¹)≤(width:Rat))
    :
    (Pairs).length≤Edge.capacity N*8+N*A.X.hub.length+N^2 ∧
      ∀ q∈Pairs,q.arity+1≤width ∧ q.Calibrated width ∧ q.Far (rosterHome A.X.hub) (prepRadius A.Z) := by
  have w := (A.sampler_width c0 a0 b).1
  have w3 : 3≤width := by have x := w.low;omega
  have R : prepRadius A.Z≤r := by rw [A.frame.radius];omega
  have slot (i : Fin g) (z : Fin N) (live : (A.priorPaint B T).staticSlot i z=true) :
      ¬Within (hubIncidence (rosterHome A.X.hub)) (prepRadius A.Z+prepRadius A.Z) (.inr i) (.inl z) :=
    T.path_anchor_far A.Z.steps B.scale A.priorBase A.X (by rw [A.frame.radius]; exact Nat.le_refl _) i z live
  have common : ∀ x∈Pairs,A.X.admissibleTest (prepRadius A.Z) width width x :=
     A.X.path_observed_pair_eligible crop Seat preGround SColorScale.ink (A.priorPaint B T)
    (A.priorSnapshot B T c0) (T.ink_supply A.Z.steps B.scale preGround) G.joint_floor.1
    (A.S.costed A.C A.high A.ok l0) (A.S.uncut_costed l0) (crop).recrop Amp0 (A.rate c0 cut s stock fine)
    Offer D₀ A.frame.low D₀ A.incidence (A.prior_geometry s l0 lv).2.1 (Nat.succ_pos _)
    (A.deck.batch.orders s) Law0 (fun i y z=>(A.working_caps c0 cut s stock fine i).joint y z)
    (prior_floor_small c0 prices) mark κ0 (A.prior_pair_seat_rate0 s c0 stock cut fine)
    (A.working_caps c0 cut s stock fine) (prepRadius A.Z) width width R R
    s.upper slot bc bo bg bl bi w.wo w.wg w3
  have size : (Pairs).length≤Edge.capacity N*8+N*A.X.hub.length+N^2 :=
     A.X.path_observed_pair_count crop Seat preGround SColorScale.ink (A.priorPaint B T)
    (A.priorSnapshot B T c0) (T.ink_supply A.Z.steps B.scale preGround) G.joint_floor.1
    (A.S.costed A.C A.high A.ok l0) (A.S.uncut_costed l0) (crop).recrop Amp0 (A.rate c0 cut s stock fine)
    Offer D₀ A.frame.low D₀ A.incidence (A.prior_geometry s l0 lv).2.1 (Nat.succ_pos _)
    (A.deck.batch.orders s) Law0 (fun i y z=>(A.working_caps c0 cut s stock fine i).joint y z)
    (prior_floor_small c0 prices) mark κ0 (A.prior_pair_seat_rate0 s c0 stock cut fine)
    (A.working_caps c0 cut s stock fine)
  exact ⟨size,fun x m=>⟨(common x m).2.2,(common x m).1,(common x m).2.1⟩⟩

set_option maxHeartbeats 1300000 in
theorem prior_pair_portfolio_static (a0 : 0<a) (v20 : 20≤N) (rank : K+1≤N)
    (bc : (2*N:Nat)*pathPrimaryCap N (2*Λ) C₀ ρ≤(width:Rat))
    (bo : ((2*(D₀+1):Nat):Rat)*(α*((D₀:Nat):Rat)*ρ⁻¹)≤(width:Rat))
    (bg : ((2*A.X.gateWidth:Nat):Rat)*(24*gateCost C₀ α ρ)≤(width:Rat))
    (bl : ((D₀:Nat):Rat)*(PColorTargets.anchorFloor G)⁻¹≤(width:Rat))
    (bi : 2*(2*α^2+4)*(ρ⁻¹*ρ⁻¹)≤(width:Rat))
    (pin : ((D₀:Nat):Rat)*(α^3*ρ⁻¹)≤(width:Rat)) :
    (Portfolio).length≤N^(3*K+13) ∧
      ∀ q∈Portfolio,q.arity+1≤width ∧ q.Calibrated width ∧ q.Far (rosterHome A.X.hub) (prepRadius A.Z) := by
  have v2 : 2≤N := by omega
  have w := (A.sampler_width c0 a0 b).1
  have w3 : 3≤width := by have x := w.low;omega
  have p := A.prior_physical_pair_static (b:=b) s c0 stock cut fine B T prices l0 lv a0 bc bo bg bl bi
  have others := A.prior_pin_library_enrollment s c0 stock cut fine B T prices v2 rank width D₀
    w3 pin A.frame.low
  have deg := A.prior_host_degree_enrollment (b:=b) s c0 B T a0
  have wide := A.prior_wide_tariff_columns_eligible s l0 c0 B T a0 b
  refine ⟨?_,?_⟩
  · unfold priorPairPortfolio
    simp only [List.length_append]
    exact prior_pair_poly_size v20 (A.prior_hubs_count s v2) p.1 others.1 (Nat.le_of_eq deg.1)
      (Nat.le_of_eq (A.prior_wide_tariff_columns_count s l0 c0 B T))
  · intro q m
    rcases List.mem_append.mp m with m|m
    · rcases List.mem_append.mp m with m|m
      · rcases List.mem_append.mp m with m|m
        · exact p.2 q m
        exact others.2 q m
      exact deg.2 q m
    exact wide q m

end BHPT.AtomPrep.Parity.PathOpening
