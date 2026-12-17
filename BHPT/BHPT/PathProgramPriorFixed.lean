module
public import BHPT.PathProgramPriorGuard
public import BHPT.PathCaseAPriorReady

@[expose] public section

namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary NativeAnchorPaint
variable {g n c d h w K k l v : Nat} {F : Family g}
    {a ζ π ε δ τ u : Rat} {G : PColorScale} {U : Orders c d h}

/-- In this calibrated path palette the spoke and joint floors actually
agree, even though a generic color target need not have this property. -/
theorem PathPrices.anchor (prices : PathPrices U n a ζ G) :
    PColorTargets.anchorFloor G=pathFloor c a := by
  rw [PColorTargets.anchorFloor,prices.sigma,prices.delta]
  have p := G.σ0
  rw [prices.sigma] at p
  have h : pathSigma c a≤pathKappa c/1000 := by rw [pathSigma,Rat.min_def];split <;>grind only
  have x : pathSigma c a≤primaryMin c/2 ∧ pathSigma c a≤pathKappa c/20 := by
    unfold pathKappa prepKappa at *
    simp only [Rat.div_def] at *
    grind only
  rw [ite_eq_left x.1,pathFloor,Rat.min_def,Rat.min_def]
  split <;> try split
  all_goals grind only

def pathPriorCutoff (w K c : Nat) (a u τ : Rat) : Nat :=
  let f := pathFloor c a
  let C := pathChart c a
  let H := primaryMax c
  let R := pathGuardCoeff w K
  max (priorChordCutoff K u (8*H))
    (max (pathDegreeSparseCutoff R 20 (48*H) (u/2000))
    (max (pathDegreeSparseCutoff R 20 ((f⁻¹+1)*H) (priorLinkRate u C/2))
    (max (pathDegreeSparseCutoff R 20 (24*C^3) (u/800))
      (priceLimit 4 24 48 τ (C^3)))))

structure PriorTicks (c : Nat) (a u δ ζ π τ : Rat) : Prop where
  pos : 0<u
  bound : u≤1
  step : 0<τ
  sample : δ≤priorPrecision u (pathChart c a) (pathFloor c a) (primaryMax c) (8*primaryMax c)
  offer : ζ≤priorPrecision u (pathChart c a) (pathFloor c a) (primaryMax c) (8*primaryMax c)
  loss : π≤priorPrecision u (pathChart c a) (pathFloor c a) (primaryMax c) (8*primaryMax c)
  horizon : τ≤priorLinkRate u (pathChart c a)
  funds : π≤u/2000
  round : π*(pathFloor c a)⁻¹≤priorLinkRate u (pathChart c a)

namespace PathOpening
variable {P : (i : Fin g)→BarePacking (F i)}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
local notation "N" => hostOrder n
local notation "D₀" => (2*hubQuota w K (hostOrder n))
local notation "Old" => pathOld w K (hostOrder n) A.X.columnCap
local notation "Sk" => pathSkeleton w K (hostOrder n)
local notation "Giant" => 2^(pathGuardCoeff w K*(Nat.log2 (Nat.log2 (hostOrder n))+1)^20)
local notation "f" => (PColorTargets.anchorFloor G)
local notation "chart" => (2+f⁻¹)
local notation "H" => (primaryMax c)
local notation "R" => (pathGuardCoeff w K)
theorem prior_direct_width : A.X.gateWidth*Old≤Giant := by
  let z := prepLevel w K N
  let V := 2^z
  have q : 0<z := A.frame.guard.pos
  have two : 2≤V := by simpa [V] using Nat.pow_le_pow_right (n:=2) (by decide) q
  have d := A.frame.poly
  change _≤V ∧ _≤V ∧ _≤V ∧ _ at d
  have p : A.X.gateWidth≤V^3 := by
    have h := Nat.mul_le_mul_left V two
    have h' := Nat.mul_le_mul_left (V*V) two
    rw [gateWidth,Nat.pow_succ,Nat.pow_two]
    omega
  have t : Old≤2^(4*z) := by
    have m : A.X.columnCap≤V := A.frame.guard.column
    have r : skeletonPerGuest N w K+7≤V := A.frame.guard.hub
    have s : Sk≤V+1 := by unfold skeletonPerGuest at r; unfold pathSkeleton; omega
    have u := Nat.mul_le_mul m s
    rw [Nat.mul_add,Nat.mul_one] at u
    have i := Nat.mul_le_mul_left V two
    have j := Nat.mul_le_mul_left (V*V) two
    have l := Nat.mul_le_mul_left (V*V*V) two
    rw [Nat.mul_comm 4 z,Nat.pow_mul,Nat.pow_succ,Nat.pow_succ,Nat.pow_two]
    change _≤V*V*V*V
    unfold pathOld
    omega
  have h := Nat.mul_le_mul p t
  change (2^z)^3*2^(4*z) ≥ _ at h
  rw [←Nat.pow_mul,←Nat.pow_add] at h
  refine Nat.le_trans h (Nat.pow_le_pow_right (by decide) ?_)
  have e : pathGuardCoeff w K*(Nat.log2 (Nat.log2 N)+1)^20=128*z^2 := by
    unfold z prepLevel pathGuardCoeff mergeLogDepth
    rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul]
    rw [show 10*2=20 by rfl]
    rw [←Nat.mul_assoc 8 (4^2),Nat.mul_assoc 128]
  rw [e,Nat.pow_two]
  have : z≤z*z := by simpa using Nat.mul_le_mul_left z q
  omega

variable (c0 : 0<c) (a0 : 0<a) (prices : PathPrices U n a ζ G)
    (ticks : PriorTicks c a u δ ζ π τ)
    (cut : pathPriorCutoff w K c a u τ≤hostOrder n)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (M : BulkSelection (A.offer c0 B T)) (margin : M.ζ=G.ζ)
local notation "Cal" => (A.X.PathPriorCalibration (A.offer c0 B T) M u chart f H (8*H) δ A.Z.loss τ D₀)

include prices cut in
theorem prior_cuts :
    priorChordCutoff K u (8*H)≤N ∧
    pathDegreeSparseCutoff R 20 (48*H) (u/2000)≤N ∧
    pathDegreeSparseCutoff R 20 ((f⁻¹+1)*H) (priorLinkRate u chart/2)≤N ∧
    pathDegreeSparseCutoff R 20 (24*(chart)^3) (u/800)≤N ∧
    priceLimit 4 24 48 τ ((chart)^3)≤N := by
  rw [prices.anchor]
  simpa only [pathPriorCutoff,Nat.max_le,pathChart,TipBook.Tape.chartRate] using cut

include prices ticks cut margin in
theorem calibrate_prior (s : NormalStock n F) : Cal := by
  have m := (primary_floor_ranges c0).2.2.2.2.2.2
  have p := PColorTargets.anchor_floor_pos (C:=G)
  have r := Rat.inv_pos.mpr p
  have cap : B.bank.scale*H≤8*H := by
    rw [B.scale]
    exact Rat.mul_le_mul_of_nonneg_right (prices.inflate c0) (by grind only)
  refine A.frame.tape.prior_calibration A.X (A.offer c0 B T) M A.incidence s.upper
    rfl u chart f H (8*H) δ A.Z.loss τ ticks.pos ticks.bound (by grind only) p
    (by grind only) (by grind only) cap ?_ A.Z.loss_pos ?_ ?_ ?_ ticks.funds ?_
    (prior_cuts prices cut).1
  · rw [prices.anchor];exact ticks.sample
  · rw [prices.anchor];exact Rat.le_trans A.frame.tape.loss ticks.loss
  · rw [margin,prices.zeta,prices.anchor];exact ticks.offer
  · rw [prices.anchor];exact ticks.horizon
  · rw [prices.anchor];exact ticks.round

include prices ticks cut margin in
theorem prior_link_for_edge (s : NormalStock n F)
    (old : M.old=A.X.skeletonEdges) (occupied : M.sk=A.X.occupied)
    (rare : M.Z=A.J.pin.exceptional) (rad : M.radius=A.X.bound.radius)
    (L : NativeAnchorPaint N g 5) (openEdge : ∀ e,L.staticEdge e=true)
    (cap : f≤1) (S : BulkSnapshot (T.bulkPaint A.Z.steps B.scale)
      (L.blockSkeleton A.X.occupied A.X.skeletonEdges) SColorScale.ink.ordinaryEdge
      G.physicalKeep chart f) :
    ∀ z h,S.fee cap z M h H δ A.Z.loss≤priorLinkRate u chart := by
  have C := A.calibrate_prior c0 prices ticks cut B T M margin s
  obtain ⟨a,b,_,d⟩ := A.prior_guard M old occupied rare rad
  have q := (primary_floor_ranges c0).2.2.2.2.2.2
  exact S.path_old_link_toll_finite cap M H δ A.Z.loss _ (by grind only) C.eps_pos
    D₀ A.frame.low C.linkThin D₀ Old Sk R 20 A.incidence a b (A.path_static L openEdge)
    d (prior_cuts prices cut).2.2.1

end PathOpening
end BHPT.AtomPrep.Parity
