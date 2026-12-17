module
public import BHPT.EdgeFibreBudget

@[expose] public section

/-! A sparse two-endpoint alarm at the original N/log³ N source
peak.  The normalization is per N, while the global mass allowance
is quadratic. -/
namespace BHPT.AtomPrep.PinMerge.FrozenHubCopies
open Coins Nibble PinSample PinSample.Meter PinColor Binary AtomDecomposition
variable {v g : Nat} {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
    (B : FrozenHubCopies H M) {P : PinArray H} {w : SourceWeights H}
    {y z : Fin v} {a τ : Rat} {Q base e : Nat}

def sparseCut (e base Q : Nat) (τ a : Rat) :=
  signedCutoff e τ (bill ((base:Rat)*a) (12*(Q:Rat)*a))

private theorem scales {x j t : Rat} (x0 : 0≤x) (j0 : 0≤j) (t0 : 0≤t)
    (budget : x*(v.log2:Rat)^3≤j)
    (τ0 : 0<τ) (large : signedCutoff e τ (bill j t)≤v) :
    let s := (dyadicScale v e τ τ0).scale
    s*(x+x)≤1/2 ∧ Block.sparsePrice s (x+x)*(2*t)≤1/2 := by
  intro s
  have h16 := (start_price _ _ _ large).1
  have h0 : 0<(v.log2:Rat) := Rat.natCast_pos.mpr (by omega)
  obtain ⟨lo,hi⟩ := price_dominates j0 t0 h0 budget
  obtain ⟨jump,burn⟩ := at_scale τ0 (bill_nonneg j0 t0) large
  have ss : 0≤s := (dyadicScale v e τ τ0).scale0
  have sq := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) ss) ss
  refine ⟨Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
    (Rat.le_trans (by grind : x+x≤4*x) lo) ss) jump,?_⟩
  have xt := Rat.mul_nonneg x0 t0
  have h : 2*(x+x)*(2*t)≤16*x*t := by grind
  have q := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h hi) sq
  rw [show 2*s*s*(2*(x+x)*(2*t))=Block.sparsePrice s (x+x)*(2*t) by
    unfold Block.sparsePrice;grind] at q
  exact Rat.le_trans q burn

/-- Either a crude count or, more usefully for growing rosters,
the already charged degree-column drift on this very bank. -/
def DriftBasis (w : SourceWeights H) (Q : Nat) : Prop :=
  (∀ x,B.fixedDrift w x≤12*(Q:Rat)*(v:Rat)) ∨ (∀ h∈H,v≤Q*h.pins)

theorem conditional_budget (v0 : 0<v) (low : B.DriftBasis w Q) (a0 : 0≤a)
    (size : (H.attach.map (fun h => Series (w h))).sum≤12*v*v)
    (ok : PairCover P w y z (a/(v:Rat))) :
    B.conditioned P≤2*(12*(Q:Rat)*a) := by
  rcases low with credit|quota
  · have vp := Rat.natCast_pos.mpr v0
    have one (u : Fin v) : a/(v:Rat)*B.fixedDrift w u≤12*(Q:Rat)*a := by
      have m := Rat.mul_le_mul_of_nonneg_left (credit u) (ratio_nonneg a0 v0)
      rw [Rat.mul_comm (12*(Q:Rat)) (v:Rat),←Rat.mul_assoc,
        Rat.div_mul_cancel (Rat.ne_of_gt vp),Rat.mul_comm a (12*(Q:Rat))] at m
      exact m
    apply Rat.le_trans (B.pair_drift ok)
    rw [Rat.mul_add]
    have h := rat_add_le (one y) (one z)
    grind only
  exact B.scalable_drift v0 quota a0 size ok

theorem pair_upper_credited (v0 : 0<v) (low : B.DriftBasis w Q) (a0 : 0≤a)
    (size : (H.attach.map (fun h => Series (w h))).sum≤12*v*v)
    (ok : PairCover P w y z (a/(v:Rat))) (peak : ∀ h j,w h j*v.log2^3≤base*v)
    (τ0 : 0<τ) (large : sparseCut e base Q τ a≤v) :
    jointMean B.stock (fun L => indicator (decide (τ≤B.factual P L-B.conditioned P)))≤
      2/(2:Rat)^dyadicOrder v e := by
  have h16 := (start_price _ _ _ large).1
  have lg : 0<v.log2^3 := Nat.pow_pos (by omega)
  let k := (base*v)/v.log2^3
  let x := (k:Rat)*(a/(v:Rat))
  let q := dyadicScale v e τ τ0
  have coeff := ratio_nonneg a0 v0
  have x0 : 0≤x := Rat.mul_nonneg Rat.natCast_nonneg coeff
  have d0 := Rat.add_nonneg x0 x0
  have jump : x*(v.log2:Rat)^3≤(base:Rat)*a := by
    have hx := divide_price v0 (Nat.div_mul_le_self (base*v) (v.log2^3)) a0
    rw [Rat.natCast_pow] at hx
    exact hx
  have j0 := Rat.mul_nonneg (Rat.natCast_nonneg (a:=base)) a0
  have t0 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤12)
    (Rat.natCast_nonneg (a:=Q))) a0
  obtain ⟨j,s⟩ := scales x0 j0 t0 jump τ0 large
  have rc : ∀ b∈B.signedRows P,b.Receipt (x+x) := by
    rw [show x+x=a/(v:Rat)*((k:Rat)+k) by unfold x;grind]
    exact B.pair_receipt ok coeff (fun h u => (Nat.le_div_iff_mul_le lg).mpr (peak h u))
  have h : Block.sparsePrice q.scale (x+x)*Block.predicted (B.signedRows P)≤1/2 := by
    rw [B.predicted_signed]
    have s0 : 0≤Block.sparsePrice q.scale (x+x) :=
      Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) q.scale0) q.scale0) d0
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
      (B.conditional_budget v0 low a0 size ok) s0) s
  have use := Block.sparse_upper (B.signedRows P) q d0 j rc h
  rw [B.source_signed,B.predicted_signed,TailScale.loss,dyadic_cost] at use
  exact use

theorem pair_upper (v0 : 0<v) (low : ∀ h∈H,v≤Q*h.pins) (a0 : 0≤a)
    (size : (H.attach.map (fun h => Series (w h))).sum≤12*v*v)
    (ok : PairCover P w y z (a/(v:Rat))) (peak : ∀ h j,w h j*v.log2^3≤base*v)
    (τ0 : 0<τ) (large : sparseCut e base Q τ a≤v) :
    jointMean B.stock (fun L => indicator (decide (τ≤B.factual P L-B.conditioned P)))≤
      2/(2:Rat)^dyadicOrder v e := by
  exact B.pair_upper_credited v0 (Or.inr low) a0 size ok peak τ0 large

end BHPT.AtomPrep.PinMerge.FrozenHubCopies
