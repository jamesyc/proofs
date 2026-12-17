module
public import BHPT.SolMarkedPinCatalogue

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Binary Coins Nibble PinMerge PinSample TerminalMoments PinColor
variable {g v K n c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} (J : TipBook R A n)
    {P : BulkPaint v g c} (O : BulkHubOffer P A.hub)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence A.hub x).length≤D₀)
    (tag : Fin c) (y z : Fin v)

theorem registered_mark_pin_sheet_fit (d G : Nat) (G0 : 0<G) (guests : g≤2*v) (cal : 2*(D₀+1)≤G)
    (big : 2*bulkReadAmplifier (D₀+1) c D₀ P.rounds d*G≤sampleScale v) :
    ∀ V∈J.registeredMarkPinSheet O D₀ degree tag,
      VerifiedReadBudget (allNativePorts v g) (V.outer P) (sampleScale v) ∧
      (∀ k,VerifiedReadBudget (planAddresses (bulkPlanSize P k) P.rounds)
        (V.middle P d k) (sampleScale v)) ∧
      (∀ k ω,VerifiedReadBudget (colorTapeAddresses P.stock (allNativePorts v g))
        (V.late P d k ω) (sampleScale v)) := by
  intro V mem
  obtain ⟨y,_,hm⟩ := List.mem_flatMap.mp mem
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hm
  let C := J.registeredMarkPin O D₀ degree tag y z
  exact C.verified P d (rosterHome A.hub) O.named (rosterIncidence A.hub)
    (roster_incidence_coverage A.hub) D₀ degree G O.order G0
    (J.registered_mark_pin_eligible O D₀ degree tag G guests cal y z) big

variable (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool) (σ : BulkTape v g c)

theorem registered_marked_is_actual :
    scoreOf ((J.registeredMarkPin O D₀ degree tag y z).late P d k ω) σ =
      scoreOf (((J.markedPinPrice O k z).column O.order O.unique D₀ degree tag y).late P d k ω) σ := by
  classical
  let L := List.finRange A.hub.length
  let C := J.registeredMarkPin O D₀ degree tag y z
  let W := J.markedPinPrice O k z
  unfold ProtectedBulkColumn.late
  rw [scoreOf,BulkColumn.late,BulkColumn.score,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  let h := A.hub.get i
  let Rw := BulkWire.late P d k ω (BulkWinner.wire h y tag)
  let w := (J.pinMarkWeight k z).rowMass h
  let w₀ := (J.pinMarkWeight (fun _=>false) z).rowMass h
  change (if k (guestSlotPort h.guest z) then 0 else
      (v:Rat)⁻¹*(w₀*(h.pins:Rat)⁻¹)*(Rw.eval σ*1)) =
      (v:Rat)⁻¹*(w*(h.pins:Rat)⁻¹)*(Rw.eval σ*1)
  let h' : A.HostHub := ⟨h,List.get_mem A.hub i⟩
  have eq := (J.pinMarkWeight k z).row_mass h'
  have eq₀ := (J.pinMarkWeight (fun _=>false) z).row_mass h'
  change w=(Series (J.pinMarkWeight k z h'):Rat) at eq
  change w₀=(Series (J.pinMarkWeight (fun _=>false) z h'):Rat) at eq₀
  rw [eq,eq₀]
  cases bit : k (guestSlotPort h.guest z)
  · have ww : J.pinMarkWeight k z h'=J.pinMarkWeight (fun _=>false) z h' := by
      funext j
      unfold pinMarkWeight
      change (if (∃ u,J.route.owner u=.inl ⟨h',j⟩) ∧ k (guestSlotPort h.guest z)=false then 1 else 0)=_
      simp [bit]
    simp [ww]
  · have ww : J.pinMarkWeight k z h'=fun _=>0 := by
      funext j
      unfold pinMarkWeight
      change (if (∃ u,J.route.owner u=.inl ⟨h',j⟩) ∧ k (guestSlotPort h.guest z)=false then 1 else 0)=0
      simp [bit]
    simp [ww,Orientation.series_map,DegreeLedger.sum_map_const,Rat.zero_mul,Rat.mul_zero]

end BHPT.AtomPrep.AtomDecomposition.TipBook
