module
public import BHPT.PathCaseAPairReports

@[expose] public section

/-! The single P3 physical quote: a genuinely uniform marked leaf
costs one dated parent role; an unmarked internal edge costs its
original double observation. Neither comparison redraws a probe. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern PinColor Decomp AtomDecomposition
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c) (M : B.Changes)

noncomputable def pathEdgeRoleFee :=
  B.pathRoleError+(1+B.floor⁻¹*B.floor⁻¹)*B.pathRoleError

noncomputable def pathEdgeForecast (a : Fin D.jobs.length) (t : LocalEdge (B.job a))
    (inside : t.high.val<(B.job a).free) (y z : Fin v) :=
  if (M a).marked t.low.val then
    leafPrice B.paint B.ink B.ground B.status B.tape (B.job a).guest y z*
      ((v:Rat)*((B.program.menu a).role B.status B.tape ⟨t.high.val,inside⟩ z))
  else (v:Rat)^2*(B.program.menu a).arc B.status B.tape t y z

theorem path_edge_forecast_upper (live : B.Current M) (loose : ∀ a,(B.cell a).Loose (M a))
    (a : Fin D.jobs.length) (t : LocalEdge (B.job a))
    (inGraph : t∈(B.job a).graph.edges) (inside : t.high.val<(B.job a).free) (y z : Fin v) :
    (v:Rat)^2*((B.policyAt M false).menu a).arc B.status B.tape t y z≤
      B.pathEdgeForecast M a t inside y z+B.pathEdgeRoleFee := by
  unfold pathEdgeForecast pathEdgeRoleFee
  let L := B.cell a
  have e0 : 0≤B.pathRoleError := B.window.err0
  have h0 := Rat.le_of_lt (Rat.inv_pos.mpr B.bank.positive)
  have prod := Rat.mul_nonneg (Rat.mul_nonneg h0 h0) e0
  by_cases tip : (M a).marked t.low.val=true
  · rw [ite_eq_left tip]
    have q := L.marked_product (M a) (loose a) B.window (live a) (B.admitted a)
      B.rate B.supply (B.prior a) (B.space a) t inGraph inside y z tip
    have h := q.upper trivial
    change (v:Rat)^2*((B.policyAt M false).menu a).arc B.status B.tape t y z-
      leafPrice B.paint B.ink B.ground B.status B.tape (B.job a).guest y z*
        ((v:Rat)*((B.program.menu a).role B.status B.tape ⟨t.high.val,inside⟩ z))≤
        B.pathRoleError+(B.floor⁻¹*B.floor⁻¹)*B.pathRoleError at h
    grind
  · rw [ite_eq_right tip]
    have q := L.unaffected_pair (M a) B.window (B.admitted a) (live a) B.rate t inGraph inside y z
      (Bool.eq_false_iff.mpr tip)
    have h := q.2
    change (v:Rat)^2*(((B.policyAt M false).menu a).arc B.status B.tape t y z-
      (B.program.menu a).arc B.status B.tape t y z)≤B.pathRoleError+B.pathRoleError at h
    grind

end BHPT.AtomPrep.PinMerge.BulkBoard
