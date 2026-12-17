module
public import BHPT.PathCaseMultiplicityCandidates
public import BHPT.NibbleMarkedWeights

@[expose] public section

/-! Uniform proposal cap for one original real endpoint at one
prescribed host, in every adaptive state, retaining the absolute
error in the P2 slot forecast. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c) (M : B.Changes)

theorem marked_candidate_mass (v0 : 0<v)
    (live : B.Current M) (loose : ∀ a,(B.cell a).Loose (M a))
    (a : Fin D.jobs.length) (x : Fin (B.job a).free) (y : Fin v)
    (mark : B.tagged M a x=true) :
    let A := B.policyAt M false
    ((A.endpointCandidates B.status B.tape a x y).map (A.normalized B.status B.tape)).sum ≤
      (B.floor⁻¹+roleError K B.amp B.floor B.δ B.error B.ε B.μ)/(v:Rat) := by
  let A := B.policyAt M false
  let K0 := B.floor⁻¹+roleError K B.amp B.floor B.δ B.error B.ε B.μ
  have p := (B.cell a).marked_one (M a) (loose a) B.window (live a) B.rate x y mark
  dsimp only
  rw [A.endpoint_candidates_mass]
  have vp : 0<(v:Rat) := Rat.natCast_pos.mpr v0
  apply Rat.le_of_mul_le_mul_right _ vp
  rw [Rat.div_mul_cancel (Rat.ne_of_gt vp),Rat.mul_comm]
  change (v:Rat)*((B.cell a).menu (M a) false).role B.status B.tape x y≤K0
  have z : (if ((B.cell a).ground.exclusions (B.job a)).pass [y] then
      slotFactor B.paint B.status B.tape B.ink.ordinarySlot (B.job a).guest y else 0)≤B.floor⁻¹ := by
    split
    · rename_i h
      have h0 := ((B.cell a).ground.clearance (B.job a) [y]).mp h
      exact (rawFactor_price _ _ (B.cell a).rate
        ((B.cell a).supply.fresh _ _ (h0.1.1 y (by simp)) _ (.inl rfl))).2
    · exact Rat.le_of_lt (Rat.inv_pos.mpr (B.cell a).rate)
  have u:=p.2
  dsimp [K0]
  grind

theorem marked_candidate_proposal (v0 : 0<v)
    (live : B.Current M) (loose : ∀ a,(B.cell a).Loose (M a))
    (a : Fin D.jobs.length) (x : Fin (B.job a).free) (y : Fin v)
    (mark : B.tagged M a x=true)
    (lam q cap : Rat) (lam0 : 0≤lam) (q0 : 0<q) (upper : lam/q≤cap)
    {ξ : Nat} {G : Hypergraph ξ ((B.policyAt M false).live B.status B.tape).length}
    (S : State G)
    (nn : ∀ e,0≤(B.policyAt M false).normalized B.status B.tape e) :
    let A := B.policyAt M false
    ((A.endpointCandidates B.status B.tape a x y).map
      (calibratedMark S (A.normalized B.status B.tape) lam q)).sum ≤
      cap*((B.floor⁻¹+roleError K B.amp B.floor B.δ B.error B.ε B.μ)/(v:Rat)) := by
  let A := B.policyAt M false
  let I := A.endpointCandidates B.status B.tape a x y
  have mul0 : 0≤lam/q := Rat.mul_nonneg lam0 (Rat.le_of_lt (Rat.inv_pos.mpr q0))
  have cap0 := Rat.le_trans mul0 upper
  have e := rat_sum_map_le I (calibratedMark S (A.normalized B.status B.tape) lam q)
    (fun e=>cap*A.normalized B.status B.tape e) (by
      intro e _
      unfold calibratedMark
      split
      · have b := Rat.mul_le_mul_of_nonneg_right upper (nn e)
        simpa only [Rat.div_def,←Rat.mul_assoc,Rat.mul_comm (A.normalized B.status B.tape e)] using b
      · exact Rat.mul_nonneg cap0 (nn e))
  rw [rat_sum_map_scale] at e
  exact Rat.le_trans e (Rat.mul_le_mul_of_nonneg_left
    (B.marked_candidate_mass M v0 live loose a x y mark) cap0)

end BHPT.AtomPrep.PinMerge.BulkBoard
