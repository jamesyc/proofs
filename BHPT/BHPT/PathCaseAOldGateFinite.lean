module
public import BHPT.PathCaseAPriorFee
public import BHPT.AtomDecompAFguard

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkSnapshot
open Coins Nibble PinColor Binary AtomDecomposition

variable {v g c : Nat} {H : List (HubPlacement v g)}
    {P : NativeAnchorPaint v g c} {bank : BulkPaint v g c} {ink : Fin c}
    {a C s : Rat} (S : BulkSnapshot bank P ink s C a) (cap : a≤1)
    {O : BulkHubOffer bank H} (M : BulkSelection O)

/-- Uniformly pay the real direct-link mask, including the deleted
old edge speakers, on the same host and the same pin bank. -/
theorem path_old_link_toll_finite
    (F δ e ε : Rat) (F0 : 0≤F) (ε0 : 0<ε) (Q : Nat)
    (pin : ∀ h∈H,v≤Q*h.pins)
    (thin : 3*δ+a⁻¹*2*(bank.bank.scale*O.upper)*e+
      ((Q:Rat)*a⁻¹)/((2^bank.rounds:Nat):Rat)+M.ζ*(a⁻¹*F)≤ε/2)
    (D U W C₀ j : Nat)
    (hosts : ∀ x,(rosterIncidence H x).length≤D)
    (old : ∀ h∈H,(oldNeighbors M.old h.site).length≤U)
    (skeleton : ∀ i,(M.sk i).length≤W)
    (edge : ∀ z,anchorReject (P.queryEdge z)≤U)
    (space : M.guardCap D U W + U≤2^(C₀*(v.log2.log2+1)^j))
    (cut : pathDegreeSparseCutoff C₀ j ((a⁻¹+1)*F) (ε/2)≤v) :
    ∀ z h,S.fee cap z M h F δ e≤ε := by
  intro z h
  let N : Rat := v
  let R := ((2^bank.rounds:Nat):Rat)
  have nv : 0<N := Rat.natCast_pos.mpr O.order
  have ni := Rat.le_of_lt (Rat.inv_pos.mpr nv)
  have ai := Rat.le_of_lt (Rat.inv_pos.mpr S.rate.positive)
  have ri := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.pow_pos (by decide : 0<2) (n:=bank.rounds))))
  let Z := (guardTargets H M.old M.sk M.Z M.radius h.val).length
  let G := (directBan P z).length
  have sizes : Z+G≤M.guardCap D U W+U :=
    Nat.add_le_add (M.guard_limit hosts old skeleton h) (edge z)
  have pos := Rat.mul_pos ε0 (Rat.inv_pos.mpr (by decide : (0:Rat)<2))
  have amp := Rat.mul_nonneg (Rat.add_nonneg ai (by decide : (0:Rat)≤1)) F0
  have pay := path_degree_sparse_fee C₀ j amp pos cut (Nat.le_trans sizes space)
  have scaled := Rat.mul_le_mul_of_nonneg_right pay ni
  change ((Z+G:Nat):Rat)*((a⁻¹+1)*F)*N⁻¹≤(ε/2)*N*N⁻¹ at scaled
  rw [Rat.natCast_add,Rat.mul_assoc (ε/2),Rat.mul_inv_cancel _ (Rat.ne_of_gt nv),Rat.mul_one] at scaled
  have side : (Z:Rat)*(a⁻¹*N⁻¹*F)+(G:Rat)*(N⁻¹*F)≤ε/2 := by
    have t := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a:=G)) ai) F0) ni
    change 0≤((G:Rat)*a⁻¹)*F*N⁻¹ at t
    have t' := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a:=Z)) F0) ni
    change 0≤(Z:Rat)*F*N⁻¹ at t'
    grind only
  have pins := Rat.natCast_pos.mpr (O.active h.val h.property)
  have f := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (pin h.val h.property))
    (Rat.le_of_lt (Rat.inv_pos.mpr pins))
  rw [Rat.natCast_mul,Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt pins),Rat.mul_one] at f
  have x := Rat.mul_le_mul_of_nonneg_right f (Rat.mul_nonneg ai ri)
  change _≤_ at x
  unfold fee BulkSelection.loss BulkLink.toll
  change 3*δ+1*a⁻¹*2*(bank.bank.scale*O.upper)*e+
    N*((((h.val.pins:Nat):Rat))⁻¹*(1*a⁻¹)*(1/R))+
    M.ζ*(1*a⁻¹*F)+(Z:Rat)*((1*a⁻¹)*N⁻¹*F)+(G:Rat)*(N⁻¹*1*F)≤ε
  simp only [Rat.div_def,Rat.one_mul,Rat.mul_one] at thin x side ⊢
  grind only

end BHPT.AtomPrep.PinMerge.BulkSnapshot
