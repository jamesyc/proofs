module
public import BHPT.PathProgramPairPortfolio
public import BHPT.PathCaseAPairReadCanonical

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
local notation "crop" => (A.S.trim A.C A.high A.ok)
local notation "mark" => (A.S.pathPreMark A.C A.high A.ok A.R)
local notation "α" => (pathAmp c)
local notation "Λ" => (primaryMax c+primaryMin c/2)
local notation "ρ" => G.jointFloor
local notation "preGround" => (A.X.scaffoldPalette.ground A.X.hub r)
local notation "Offer" => (A.offer c0 B T)
local notation "width" => (pathSamplerPrice w K c b N a)


private theorem amplitude0 (q : Rat) (q0 : 0≤q) : 0≤2*q^2+4 :=
  Rat.add_nonneg (Rat.mul_nonneg (by decide) (Rat.pow_nonneg q0)) (by decide)

set_option quotPrecheck false
local notation "P0" => (Rat.le_trans (by decide : (0:Rat)≤1) (amp c).1)
local notation "K0" => (show 0≤prepKappa c from by
  have p := (primary_floor_ranges c0).2.2.2.2.1
  unfold prepKappa
  simp only [Rat.div_def]
  have inv : 0≤(2:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (by decide))
  exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt p) inv) inv)
local notation "cap" => (2*α^2+4)
local notation "cap0" => (amplitude0 α P0)
local notation "Inside" => (SeatPlan.path_predraw_interior_cap crop Seat mark
    (A.deck.batch.orders s) K0 P0 (A.prior_pair_seat_rate0 s c0 stock cut fine)
    (A.rate c0 cut s stock fine) (A.working_caps c0 cut s stock fine))
local notation "Need" => (PathInteriorProbe.menu preGround Paint SColorScale.ink Seat mark
    (T.ink_supply A.Z.steps B.scale preGround) G.joint_floor.1 cap0 (Nat.succ_pos _) Inside)
local notation "Have" => (A.priorPhysicalPairColumns s c0 stock cut fine B T prices l0 lv)

theorem prior_interior_part : Need⊆Have :=
  fun _ m=>List.mem_append_right _ m

variable (H : BulkBoard A.R (hostOrder n) 5) (M : H.Changes)
  (paint : (T.bulkPaint A.Z.steps B.scale)=H.paint) (ink : SColorScale.ink=H.ink)
  (roster : A.X.hub=H.bank.roster)
  (reach : A.X.bound.radius=H.reach) (sparse : A.X.scaffoldPalette=H.sparse)
  (seat : (A.working c0 cut s stock fine)=H.readSeat)
  (tag : ∀ a x,(A.S.pathPreMark A.C A.high A.ok A.R) a x=(M a).marked x)

local notation "trueMark" => (fun a x=>(M a).marked x)

include seat tag in
theorem prior_interior_cap_actual :
    ∀ i y z,H.readSeat.pathPairInterior trueMark i y z≤cap*(N:Rat) := by
  intro i y z
  have eq : mark=trueMark := funext fun a=>funext (tag a)
  rw [←seat,←eq]
  exact Inside i y z

include paint ink roster reach sparse seat tag in
theorem prior_interior_reads_actual (d₀ : Nat) (keep : BulkKeep N g)
    (ω : PlanAddress (bulkPlanSize H.paint keep)→Bool) (δ e : Rat)
    (read : ∀ q∈Have,q.Read H.paint d₀ keep ω H.tape δ e) (sup : InkSupply H.paint H.ink H.ground ρ) :
    ∀ q∈PathInteriorProbe.menu H.ground H.paint H.ink H.readSeat trueMark sup G.joint_floor.1
      cap0 (Nat.succ_pos _) (A.prior_interior_cap_actual s c0 stock cut fine H M seat tag),
      q.Read H.paint d₀ keep ω H.tape δ e := by
  have equality : (preGround).banned=H.ground.banned := by
    change (A.X.scaffoldPalette.ground A.X.hub r).banned=(H.sparse.ground H.bank.roster H.reach).banned
    have sameGround (Z Z' : SparsePalette N g) (X X' : List (HubPlacement N g))
        (r₁ r₂ : Nat) (zs : Z=Z') (hh : X=X') (rr : r₁=r₂) :
        (Z.ground X r₁).banned=(Z'.ground X' r₂).banned := by subst Z' X' r₂;rfl
    exact sameGround _ _ _ _ _ _ sparse roster reach
  exact H.path_interior_registered_actual M preGround Paint SColorScale.ink Seat mark roster reach
    equality paint ink seat tag (T.ink_supply A.Z.steps B.scale preGround) G.joint_floor.1
    cap0 (Nat.succ_pos _) Inside d₀ keep ω H.tape rfl
    (fun q m=>read q (A.prior_interior_part s c0 stock cut fine B T prices l0 lv m)) sup
    (A.prior_interior_cap_actual s c0 stock cut fine H M seat tag)

end BHPT.AtomPrep.Parity.PathOpening
