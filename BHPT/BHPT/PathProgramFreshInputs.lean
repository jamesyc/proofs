module
public import BHPT.PathProgramPriorRead
public import BHPT.PathCaseAOriginalStartBudget
public import BHPT.PathCaseAFreshMaskedJoin

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments FrozenHubCopies
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot FamilyAnchorState NativeAnchorRun
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
local notation "N" => (hostOrder n)
local notation "rate" => (2*(2+(PColorTargets.anchorFloor G)⁻¹)^4/(N:Rat))

def pathFreshScale (c : Nat) (a : Rat) : Nat := max (natCeil (2*(pathChart c a)^4)) (pathSamplerCost c)

include A in
theorem fresh_rank_room : K+1≤N := by
  have x := A.frame.sc.large
  have y := A.frame.sc.room
  have q := A.frame.sc.cover
  have p : baseCut w K N≤N := Nat.div_le_self ..
  have r : 0<hubDivisor w K N := by
    unfold hubDivisor logPower
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
  have v : hubDivisor w K N≥2 := by
    unfold hubDivisor logPower
    have m : 2≤(max 2 (N).log2)^10 :=
      by simpa only [Nat.pow_one] using (Nat.pow_le_pow_left (Nat.le_max_left 2 (N).log2) 10
        |> Nat.le_trans (by decide : 2≤2^10))
    exact Nat.le_trans m (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  have u : baseCut w K N*2≤N := by
    unfold baseCut
    exact Nat.le_trans (Nat.mul_le_mul_left _ v) (Nat.div_mul_le_self ..)
  omega

noncomputable def freshPaint : NativeAnchorPaint N g 5 :=
  T.anchorPaint A.Z.steps B.scale (TipBook.Tape.guestOpen A.X) (fun _=>true) A.priorBase

theorem fresh_prior_identity :
    (A.freshPaint B T).blockSkeleton A.X.occupied A.X.skeletonEdges=A.priorPaint B T := rfl

theorem fresh_slot_budget (i : Fin g) :
    anchorReject ((A.priorPaint B T).staticSlot i)≤
      pathSkeleton w K N+((2*hubQuota w K N)+1)^A.X.bound.radius := by
  apply Nat.le_trans (T.path_anchor_slot_loss A.Z.steps B.scale A.priorBase A.X i)
  rw [←A.frame.degree]
  apply Nat.add_le_add_right
  rw [Scaffold.occupied,List.length_map]
  exact A.path_skeleton i

theorem fresh_edge_budget (x : Fin N) :
    anchorReject ((A.priorPaint B T).queryEdge x)≤pathOld w K N A.X.columnCap :=
  A.path_static (A.freshPaint B T) (fun _=>rfl) x

theorem fresh_degree_terms (fit : Fits n A.deck.batch.family) (c0 : 0<c) (a0 : 0<a)
    (prices : PathPrices U n a ζ G) (logs : 16≤Nat.log2 (hostOrder n))
    (large : 2*pathFreshScale c a≤N) :
    DegreeTerms A.S.D N (pathFreshScale c a) rate := by
  obtain ⟨bits,_,small⟩ := degree_load_bits logs
  have p0 := path_floor_pos c0 a0
  have c0' : 0<pathChart c a := by unfold pathChart TipBook.Tape.chartRate;have h := Rat.inv_pos.mpr p0; grind only
  have b0 : 0<2*(pathChart c a)^4 := Rat.mul_pos (by decide) (Rat.pow_pos c0')
  have scaled : 2*(pathChart c a)^4≤(pathFreshScale c a:Rat) :=
    Rat.le_trans (natCeil_between _ (Rat.le_of_lt b0)).1
      (Rat.natCast_le_natCast.mpr (Nat.le_max_left ..))
  have v0 : 0<(N:Rat) := Rat.natCast_pos.mpr (Nat.succ_pos _)
  have r0 : 0≤rate := by
    rw [prices.anchor]
    exact Rat.mul_nonneg (Rat.le_of_lt b0) (Rat.le_of_lt (Rat.inv_pos.mpr v0))
  have pos : (0:Rat)<(pathFreshScale c a:Rat) := by grind only
  refine ⟨⟨n,fit,rfl⟩,logs,Rat.natCast_pos.mp pos,large,r0,?_,?_⟩
  · rw [prices.anchor,Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt v0)]
    exact scaled
  · exact fun i x h=>Nat.le_trans (A.S.cap i x h)
      ((Nat.le_div_iff_mul_le bits).mpr (Nat.le_trans (Nat.mul_le_mul_left _ small) A.frame.sc.sparse))

theorem old_charge_within_fresh (v c : Nat) (a : Rat) :
    (8+loadMultiple (pathSamplerCost c))*v≤(8+loadMultiple (pathFreshScale c a))*v := by
  have h : pathSamplerCost c≤pathFreshScale c a := Nat.le_max_right ..
  apply Nat.mul_le_mul_right v
  apply Nat.add_le_add_left
  unfold loadMultiple
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)

end BHPT.AtomPrep.Parity.PathOpening
