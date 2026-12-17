module
public import BHPT.AtomDecompANprior

@[expose] public section

/-! Same all-pattern envelopes and same predeclared price table.
The veto and external factors of a pattern are not changed here. -/
namespace BHPT.AtomPrep.SpurChain
open Coins Binary Nibble BulkPattern PinMerge
variable {v g K c : Nat} {p α : Rat} {S : AtomTemplate v g} {E : EdgeLaw v}
    {R : RootedBulk S} (U : SpurChain R) (B : TrialBounds E p)

theorem price_positive (X : BulkPattern v) (pos : 0<S.free) (size : X.length=S.free)
    (u : Fin v) : 0≤U.unitPrice B X u := by
  rw [U.cost_eq B X size pos]
  exact PinMerge.price_positive R B _ pos ((Spur.erase_size _ X).trans size) u

theorem unit_price_bound (pos : 0<S.free) (X : BulkPattern v) (size : X.length=S.free)
    (α : Rat) (rate : (v:Rat)*p≤α) (u : Fin v) :
    Box (U.unitPrice B X u) (α^(pins X).length) := by
  rw [U.cost_eq B X size pos]
  have b := PinMerge.unit_price_bound R B pos _ ((Spur.erase_size U.marked X).trans size) α rate u
  have t := Spur.pow_mono (Spur.one_rate B rate) (Spur.fewer U.marked X)
  exact ⟨Rat.le_trans (Rat.neg_le_neg t) b.1,Rat.le_trans b.2 t⟩

theorem unitAverage_bound (X : BulkPattern v) (pos : 0<S.free) (size : X.length=S.free)
    (rate : (v:Rat)*p≤α) : 0≤U.unitAverage B X ∧ U.unitAverage B X≤α^(pins X).length := by
  rw [U.average_eq B X size pos]
  have b := PinMerge.unitAverage_bound R B _ pos ((Spur.erase_size U.marked X).trans size) rate
  exact ⟨b.1,Rat.le_trans b.2 (Spur.pow_mono (Spur.one_rate B rate) (Spur.fewer U.marked X))⟩

theorem unitAverage_bare (X : BulkPattern v) (bare : ¬0<S.fixed) (u : Fin v) :
    U.unitAverage B X=U.unitPrice B X u := by
  have q (z : Fin v) : U.unitPrice B X z=U.unitPrice B X u := by
    simp only [unitPrice,atAnchor,RootedBulk.atAnchor,ite_eq_right bare]
  unfold unitAverage
  rw [List.map_congr_left (fun z _ => show E.onHost z * U.unitPrice B X z=
    U.unitPrice B X u*E.onHost z by rw [q z,Rat.mul_comm])]
  rw [rat_sum_map_scale,marginal_normalized E B.order_pos,Rat.mul_one]

theorem table_mem (J : List (BulkWriter v p)) (X : BulkPattern v)
    (listed : (⟨E,B⟩ : BulkWriter v p)∈J) (rank : S.free≤K)
    (fixed : 0<S.fixed) (free : 0<S.free) (size : X.length=S.free) (rate : (v:Rat)*p≤α) :
    U.unitPrice B X∈BulkWriter.table J K α (Spur.erase U.marked X) := by
  rw [U.cost_eq B X size free]
  exact BulkWriter.table_mem J K α _ R B listed rank fixed free
    ((Spur.erase_size _ X).trans size) rate

theorem unit_price_average {P : BulkPaint v g c} {H : List (HubPlacement v g)}
    (A : BulkHubOffer P H) (h : HubPlacement v g) (eq : A.profile h.site=E.first)
    (X : BulkPattern v) : BulkLink.reference A h (U.unitPrice B X)=
      (v:Rat)^(pins X).length * ((List.finRange v).map fun u =>
        E.onHost u * price (U.atAnchor B u) X).sum := by
  unfold BulkLink.reference anchorSum unitPrice EdgeLaw.onHost
  rw [eq,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  grind

end BHPT.AtomPrep.SpurChain
