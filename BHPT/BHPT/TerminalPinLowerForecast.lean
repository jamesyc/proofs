module
public import BHPT.SharedDyadicSize
public import BHPT.TerminalPinLowerChoice

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkHubOffer
open Coins Nibble PinColor Binary
variable {v g c : Nat} {H : List (HubPlacement v g)} {P : BulkPaint v g c}
variable (A : BulkHubOffer P H)

/-- Same-tape signed column, true structural mask debit and
selected quota ceiling give the lower retention drift. -/
theorem lower_drift_from_observed (D : Nat) (degree : ∀ x,(rosterIncidence H x).length≤D)
    (tag : Fin c) (y : Fin v) (d : Nat) (k : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize P k)→Bool) (σ : BulkTape v g c)
    (quota : ∀ h∈H,h.pins≤P.bank.selectedHubCount P.rounds d k (rosterHubTest h) ω)
    (p ζ η Q I : Rat) (keep : P.keepRate=fun _=>p)
    (p0 : 0<p) (p1 : p≤1) (z0 : 0≤ζ) (s : P.bank.scale=inflation p ζ)
    (obs : Box (scoreOf ((A.incomingColumn D degree tag y).late P d k ω) σ-
      (A.incomingColumn D degree tag y).Estimate P) η)
    (shown : A.incomingIdeal y-Q≤A.incomingMasked y) (cap : A.incomingIdeal y≤I)
    (ceiling : ∀ h∈H,((nativeHubSelectedCopies P.bank P.rounds d k ω h).length:Rat)≤(1+2*ζ)*(h.pins:Rat))
    (fee : 0≤(1+ζ)*Q+(η*(v:Rat)+(H.length:Rat)/((2^P.rounds:Nat):Rat))+ζ*I) :
    A.incomingIdeal y-((1+ζ)*Q+(η*(v:Rat)+(H.length:Rat)/((2^P.rounds:Nat):Rat))+ζ*I)≤
      (A.frozen d k ω quota).fixedDrift (fun _ _=>1) y := by
  let L : Rat := η*(v:Rat)+(H.length:Rat)/((2^P.rounds:Nat):Rat)
  have o := (A.incoming_selected D degree tag y d k ω σ p ζ η keep p0 p1 (by grind) s obs).1
  change -L≤(H.map (fun h=>BulkWinner.occupied P d k ω h y)).sum-(1+ζ)*A.incomingMasked y at o
  have b : (1+ζ)*A.incomingMasked y-L≤(H.map (fun h=>BulkWinner.occupied P d k ω h y)).sum := by grind
  let S := (A.frozen d k ω quota).fixedDrift (fun _ _=>1) y
  have r := A.paid_incoming_lower d k ω quota y ζ z0 S L Q 0 I b shown cap
    (show S-0≤S by grind) ceiling (by grind)
  simpa only [Rat.mul_zero,Rat.add_zero] using r

end BHPT.AtomPrep.PinMerge.BulkHubOffer

namespace BHPT.AtomPrep.PinSample
open Nibble
/-- Explicit host-order bound for the logarithmic retention debit. -/
def pinRetentionCutoff (D J : Nat) (ε : Rat) : Nat :=
  DyadicSize.logCut (4*(retentionScale D ε:Rat)*((J+3:Nat):Rat)*ε⁻¹)

theorem pin_retention_large (D J N : Nat) (ε : Rat) (e0 : 0<ε)
    (large : pinRetentionCutoff D J ε≤N) :
    ((retentionScale D ε*dyadicOrder N J:Nat):Rat)≤ε*(N:Rat)/2 := by
  obtain ⟨b,A⟩ := DyadicSize.logCut_spec _ N large
  let h := (N.log2:Rat)
  have h1 : 1≤h := Rat.natCast_le_natCast.mpr (show 1≤N.log2 by omega)
  have h0 : 0≤h := Rat.natCast_nonneg
  have C : h^3≤(N:Rat) := by
    rw [←Rat.natCast_pow]
    exact Rat.natCast_le_natCast.mpr (log_cube N b)
  have hsq : h*h≤h^3 := by
    rw [show h^3=h*h*h by simp [Rat.pow_succ]]
    have z := Rat.mul_le_mul_of_nonneg_left h1 (Rat.mul_nonneg h0 h0)
    rwa [Rat.mul_one] at z
  have e := Rat.inv_mul_cancel _ (Rat.ne_of_gt e0)
  have T := Rat.mul_le_mul_of_nonneg_right A (Rat.le_of_lt e0)
  have U := Rat.mul_le_mul_of_nonneg_right T h0
  change ((4*(retentionScale D ε:Rat)*((J+3:Nat):Rat)*ε⁻¹)*ε)*h≤(h*ε)*h at U
  have U' : 4*(retentionScale D ε:Rat)*((J+3:Nat):Rat)*h≤ε*(h*h) := by
    have f : (4*(retentionScale D ε:Rat)*((J+3:Nat):Rat)*ε⁻¹)*ε=
      4*(retentionScale D ε:Rat)*((J+3:Nat):Rat) := by rw [Rat.mul_assoc,e,Rat.mul_one]
    rw [f] at U
    grind
  have V := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hsq C) (Rat.le_of_lt e0)
  unfold dyadicOrder
  simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat,Rat.div_def]
  have z := Rat.mul_le_mul_of_nonneg_left h1 (show 0≤(retentionScale D ε:Rat)*((J+3:Nat):Rat)
    from Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
  have w := Rat.mul_inv_cancel 2 (by decide)
  change 0≤_ at h0
  grind

theorem pin_retention_few (N J m : Nat) (size : m≤N^J) :
    m<2^dyadicOrder N J := by
  let b := N.log2+1
  have h : N≤2^b := Nat.le_of_lt (Nat.lt_log2_self (n := N))
  have u := Nat.le_trans size (Nat.pow_le_pow_left h J)
  rw [←Nat.pow_mul] at u
  have d : b*J<dyadicOrder N J := by
    unfold dyadicOrder
    change b*J<(J+3)*b
    have e : (J+3)*b=b*J+3*b := by rw [Nat.add_mul,Nat.mul_comm J b]
    rw [e]
    have pos : 0<3*b := Nat.mul_pos (by omega) (by dsimp [b]; omega)
    omega
  exact Nat.lt_of_le_of_lt u (Nat.pow_lt_pow_right (by decide) d)
end BHPT.AtomPrep.PinSample

namespace BHPT.AtomPrep.PinMerge.BulkHubOffer
open Coins Nibble PinColor Binary
variable {v g c : Nat} {H : List (HubPlacement v g)} {P : BulkPaint v g c}
variable (A : BulkHubOffer P H)

/-- The literal mask loss bound at the target host. -/
def incomingGuardFee (old : List (Edge v))
    (sk : Fin g→List (Fin v)) (Z : List (Fin v)) (r D : Nat) (M : Rat) (y : Fin v) : Rat :=
  M*((D*(1+(oldNeighbors old y).length+(PinColumnGuard.skeletonRows sk y).length+
    (D+1)^r+Z.length*D):Nat):Rat)

/-- Use one paid injection for the required incoming degrees and
every previously budgeted pin test. The successful pre-pin columns
are read on the same tape that determines the eligible bank. -/
theorem choose_incoming_from_observed {β : Type} (D : Nat)
    (degree : ∀ x,(rosterIncidence H x).length≤D)
    (tag : Fin c) (d : Nat) (k : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize P k)→Bool) (σ : BulkTape v g c)
    (quota : ∀ h∈H,h.pins≤P.bank.selectedHubCount P.rounds d k (rosterHubTest h) ω)
    (old : List (Edge v)) (sk : Fin g→List (Fin v)) (Z : List (Fin v)) (r : Nat)
    (mask : A.mask=actualPinMask H old sk Z r)
    (M : Rat) (M0 : 0≤M) (face : ∀ x y,Box (A.profile x y) M)
    (pinCap : ∀ h∈H,h.pins≤v)
    (p ζ : Rat) (η I : Fin v→Rat) (keep : P.keepRate=fun _=>p)
    (p0 : 0<p) (p1 : p≤1) (z0 : 0≤ζ) (s : P.bank.scale=inflation p ζ)
    (obs : ∀ y,Box (scoreOf ((A.incomingColumn D degree tag y).late P d k ω) σ-
      (A.incomingColumn D degree tag y).Estimate P) (η y))
    (upper : ∀ y,A.incomingIdeal y≤I y)
    (ceiling : ∀ h∈H,((nativeHubSelectedCopies P.bank P.rounds d k ω h).length:Rat)≤(1+2*ζ)*(h.pins:Rat))
    (ε : Rat) (e0 : 0<ε) (cap : Fin v→Nat)
    (fee : ∀ y, let b := (1+ζ)*incomingGuardFee old sk Z r D M y+
        (η y*(v:Rat)+(H.length:Rat)/((2^P.rounds:Nat):Rat))+ζ*I y
      0≤b ∧ (0<cap y→(cap y:Rat)+ε*(v:Rat)+b≤A.incomingIdeal y))
    (J : Nat) (hosts : g≤2*v) (large : PinSample.pinRetentionCutoff (2*(D+1)) J ε≤v)
    (T : List β) (test : β→List (List (A.frozen d k ω quota).Copy)→Bool)
    (size : T.length+v≤v^J)
    (rare : ∀ t∈T,PinSample.jointMean (A.frozen d k ω quota).stock
      (fun L=>indicator (test t L))≤((2:Rat)^dyadicOrder v J)⁻¹) :
    let B := A.frozen d k ω quota
    ∃ L,∃ paid : PinSample.Joint B.stock L,
      (∀ t∈T,test t L=false) ∧
      (∀ x,cap x≤(B.allocation paid).incomingDegree x) ∧
      (∀ h j,∃ u∈nativeHubSelectedCopies B.bank B.n B.d B.keep B.tape h.val,
        (B.allocation paid).assigned h j=B.copyName u) := by
  intro B
  refine B.choose_incoming_at_margin T test cap D (dyadicOrder v J) hosts degree ε e0
    (fun y pos=>?_) (PinSample.pin_retention_large _ _ _ ε e0 large)
    (PinSample.pin_retention_few _ _ _ size) rare
  have loss := (A.incoming_mask_loss old sk Z r D degree y mask M M0 face pinCap).2
  have shown : A.incomingIdeal y-incomingGuardFee old sk Z r D M y≤A.incomingMasked y := by
    change A.incomingIdeal y-A.incomingMasked y≤incomingGuardFee old sk Z r D M y at loss
    grind
  have drift := A.lower_drift_from_observed D degree tag y d k ω σ quota p ζ (η y)
    (incomingGuardFee old sk Z r D M y) (I y) keep p0 p1 z0 s (obs y)
    shown (upper y) ceiling (fee y).1
  have b := (fee y).2 pos
  change (cap y:Rat)+ε*(v:Rat)≤(A.frozen d k ω quota).fixedDrift (fun _ _=>1) y
  grind

end BHPT.AtomPrep.PinMerge.BulkHubOffer
