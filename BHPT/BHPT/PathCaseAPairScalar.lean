module
public import BHPT.PathCaseAPairFee
public import BHPT.PathCaseASlotScalar
public import BHPT.TerminalPhysicalDebit

@[expose] public section

/-! Explicit fee for one actual physical edge. The two orientation
role errors are paid against the complete original inside-edge agenda;
the exact prior-incidence volume separately controls the host debt. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary Decomp PinColor AtomDecomposition
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g→Nat} (B : BulkBoard R v c)

theorem path_inside_width_le (i : Fin g) :
    B.pathInWidth i≤2*B.pathSlotWidth i := by
  unfold pathInWidth pathSlotWidth
  rw [←rat_sum_map_scale]
  apply rat_sum_map_le
  intro a _
  have adj : (B.job a).inside.length≤(B.job a).graph.edges.length := List.length_filter_le _ (B.job a).graph.edges
  have pos : 0<(B.job a).free := R.free_pos B.label B.slots B.edges a
  have edge := (B.job a).edgeBound
  have count : (B.job a).inside.length≤2*(B.job a).free := by
    change (B.job a).inside.length≤_
    exact Nat.le_trans adj (by omega)
  simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr count

theorem path_physical_error_paid (cost : D.Costed w v limit)
    (within : ∀ i,(F i).order≤v) (rows : g≤2*v) (A J : Nat) {s : Rat}
    (deg : ∀ z,B.hostLedger z (fun i => (F i).graph.degree)≤A*v)
    (links : ∀ z,B.hostLedger z (fun i => (D i).linkDegree)≤J)
    (roleSmall : B.pathRoleError*(24+2*(A:Rat))≤s/4)
    (linkSmall : BulkDemand.publicCap K B.amp B.floor B.δ B.error B.μ*(J:Rat)≤(v:Rat)*(s/8))
    (f : Edge v) :
    B.pathPhysicalError f≤(v:Rat)^2*(s/2) := by
  let p := B.pathRoleError
  let h := BulkDemand.publicCap K B.amp B.floor B.δ B.error B.μ
  have p0 : 0≤p := B.window.err0
  have h0 : 0≤h := B.publicCap_nonneg
  have v0 : 0≤(v:Rat) := Rat.natCast_nonneg
  have V0 := Rat.pow_nonneg (n:=2) v0
  have inside (i : Fin g) : B.pathInWidth i≤6*(v:Rat) := by
    have x := Rat.mul_le_mul_of_nonneg_left (B.path_width_le cost i (within i)) (by decide : (0:Rat)≤2)
    have y := Rat.le_trans (B.path_inside_width_le i) x
    change _≤2*(3*(v:Rat)) at y
    simpa only [←Rat.mul_assoc,show (2:Rat)*3=6 from by grind] using y
  have two0 := Rat.mul_nonneg (by decide : (0:Rat)≤2) p0
  have r := rat_sum_map_le (List.finRange g) (fun i=>2*p*B.pathInWidth i)
    (fun _=>2*p*(6*(v:Rat)))
    (fun i _=>Rat.mul_le_mul_of_nonneg_left (inside i) two0)
  rw [rat_sum_const,List.length_finRange] at r
  have gcap : (g:Rat)≤2*(v:Rat) := by
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr rows
  have i0 := Rat.mul_nonneg two0 (Rat.mul_nonneg (by decide : (0:Rat)≤6) v0)
  have inCap := Rat.le_trans r (Rat.mul_le_mul_of_nonneg_right gcap i0)
  have host (z : Fin v) : B.hostDebt z≤p*((A:Rat)*(v:Rat))+(v:Rat)*(s/8) := by
    have d : (B.hostLedger z (fun i => (F i).graph.degree):Rat)≤(A:Rat)*(v:Rat) := by
      simpa only [Rat.natCast_mul] using Rat.natCast_le_natCast.mpr (deg z)
    have l := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (links z)) h0) linkSmall
    exact sum_le (Rat.mul_le_mul_of_nonneg_left d p0) l
  have doors := Rat.mul_le_mul_of_nonneg_left (sum_le (host f.high) (host f.low)) v0
  have joint := sum_le inCap doors
  have pay := Rat.mul_le_mul_of_nonneg_left roleSmall V0
  unfold pathPhysicalError
  change ((List.finRange g).map fun i=>2*p*B.pathInWidth i).sum+_≤_
  change (v:Rat)^2*(p*(24+2*(A:Rat)))≤(v:Rat)^2*(s/4) at pay
  simp only [Rat.pow_succ,Rat.div_def] at pay ⊢ linkSmall joint
  grind

end BHPT.AtomPrep.PinMerge.BulkBoard
