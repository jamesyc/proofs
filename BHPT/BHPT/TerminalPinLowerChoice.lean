module
public import BHPT.TerminalPinLowerBudget
public import BHPT.AtomPinSourceJoin

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.FrozenHubCopies
open Coins Nibble PinColor Binary
variable {v g : Nat} {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
variable (B : FrozenHubCopies H M)

theorem unit_score_is_incoming {L : List (List B.Copy)} (paid : PinSample.Joint B.stock L)
    (y : Fin v) :
    PinSample.fibreSum ((B.fixedScores (fun _ _=>1) y).map Prod.snd) L=
      (B.allocation paid).incomingDegree y := by
  rw [B.real_fixed_score paid]
  unfold ActualHubAllocation.incomingDegree
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  rw [Orientation.series_map]
  unfold count
  induction (List.finRange h.val.pins) with
  | nil => rfl
  | cons j A ih =>
    by_cases a : ((B.allocation paid).assigned h j).tip=y <;>
      simp [a,ih,Nat.add_comm]

/-- All actual incoming physical pin counts clear their cutoffs
in the very same allocation as the other pin tests. Given a
uniform linear slack in true conditional means, this proves the
product budget rather than asking callers to supply it. -/
theorem choose_incoming_at_margin {β : Type} (T : List β)
    (test : β→List (List B.Copy)→Bool) (cap : Fin v→Nat)
    (D bits : Nat) (hosts : g≤2*v)
    (degree : ∀ x,(rosterIncidence H x).length≤D)
    (ε : Rat) (e0 : 0<ε)
    (gap : ∀ y,0<cap y→(cap y:Rat)+ε*(v:Rat)≤B.fixedDrift (fun _ _=>1) y)
    (large : ((PinSample.retentionScale (2*(D+1)) ε*bits:Nat):Rat)≤ε*(v:Rat)/2)
    (few : T.length+v<2^bits)
    (rare : ∀ t∈T,PinSample.jointMean B.stock (fun L=>indicator (test t L))≤((2:Rat)^bits)⁻¹) :
    ∃ L,∃ paid : PinSample.Joint B.stock L,
      (∀ t∈T,test t L=false) ∧
      (∀ x,cap x≤(B.allocation paid).incomingDegree x) ∧
      (∀ h j,∃ k∈nativeHubSelectedCopies B.bank B.n B.d B.keep B.tape h.val,
        (B.allocation paid).assigned h j=B.copyName k) := by
  let K := PinSample.retentionScale (2*(D+1)) ε
  have n0 : 0<K := PinSample.retention_scale_pos _ _
  have order : H.length≤2*(D+1)*v := by
    apply Nat.le_trans (bulk_roster_length H B.unique D degree)
    rw [Nat.mul_assoc,Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ hosts
  have spare : (((T.length+v:Nat):Rat)*((2:Rat)^bits)⁻¹)<1 := by
    have b : (((T.length+v:Nat):Rat))<((2:Rat)^bits) := by exact_mod_cast few
    have z : 0<(2:Rat)^bits := Rat.pow_pos (by decide)
    have r := Rat.mul_lt_mul_of_pos_right b (Rat.inv_pos.mpr z)
    simpa only [Rat.mul_inv_cancel _ (Rat.ne_of_gt z)] using r
  have budget (x : Fin v) (pos : 0<cap x) :
      ((B.fixedScores (fun _ _=>1) x).map (fun f=>1+(PinSample.lowerBase K K-1)*f.mean)).prod≤
      (PinSample.lowerBase K K)^cap x*((2:Rat)^bits)⁻¹ := by
    apply PinSample.retention_budget_at_margin (B.fixedScores (fun _ _=>1) x) (2*(D+1)) v (cap x) bits ε e0
    · simpa only [fixedScores,List.length_map,List.length_attach] using order
    · exact B.fixed_unit_is_binary x
    · rw [B.fixed_drift]; exact gap x pos
    · exact large
  obtain ⟨L,paid,W,X,Q⟩ := B.choose_incoming_with T test cap
    (PinSample.lower_base_pos K K n0 n0) (PinSample.lower_base_le_one K K n0 n0) rare (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (by decide)))) budget spare
  exact ⟨L,paid,W,fun x => B.unit_score_is_incoming paid x ▸ X x,Q⟩

end BHPT.AtomPrep.PinMerge.FrozenHubCopies
