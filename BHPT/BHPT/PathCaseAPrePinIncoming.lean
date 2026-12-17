module
public import BHPT.PathCaseAPrePaintMenu
public import BHPT.TerminalPinMargin

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkSelection
open Coins Nibble PinColor Binary
variable {v g c : Nat} {H : List (HubPlacement v g)} {P : BulkPaint v g c}
    {A : BulkHubOffer P H} (M : BulkSelection A)
    (D : Nat) (degree : ∀ x,(rosterIncidence H x).length≤D) (tag : Fin c)

theorem path_incoming_observed (y : Fin v) (η : Rat)
    (obs : Box (scoreOf ((A.incomingColumn D degree tag y).late P M.d M.k M.ω) M.σ-
      (A.incomingColumn D degree tag y).Estimate P) η) :
    Box ((H.map (fun h=>BulkWinner.occupied P M.d M.k M.ω h y)).sum-(1+M.ζ)*A.incomingMasked y)
      (η*(v:Rat)+(H.length:Rat)/((2^P.rounds:Nat):Rat)) := by
  rw [A.incoming_column_score,A.incoming_column_estimate] at obs
  have read := obs.mul (show Box (v:Rat) (v:Rat) from ⟨by grind,Rat.le_refl⟩)
  have inv := Rat.inv_mul_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr A.order))
  have fac (m n : Rat) : ((v:Rat)⁻¹*m-(v:Rat)⁻¹*n)*(v:Rat)=m-n := by grind
  rw [fac] at read
  have f := sum_box H _ _ fun h m=>
    A.expected_shore h m y tag M.p M.q M.ζ M.keep M.p0 M.p1 M.q0 M.q1 M.z M.scale
  rw [rat_sum_map_sub,rat_sum_map_scale,rat_sum_const] at f
  change Box (_-(1+M.ζ)*A.incomingMasked y) _ at f
  have q := read.add f
  have e : (H.length:Rat)*(1/((2^P.rounds:Nat):Rat))=(H.length:Rat)/((2^P.rounds:Nat):Rat) := by
    simp only [Rat.div_def,Rat.one_mul]
  rw [e] at q
  have finish (a b c : Rat) : a-b+(b-c)=a-c := by grind
  rwa [finish] at q

def pathIncomingFee (y : Fin v) (η G I : Rat) : Rat :=
  (1+M.ζ)*BulkHubOffer.incomingGuardFee M.old M.sk M.Z M.radius D G y+
    (η*(v:Rat)+(H.length:Rat)/((2^P.rounds:Nat):Rat))+M.ζ*I

/-- Applies to distinct keep rates on the actual physical/slot shores. The sole
input score is the unweighted incoming column on the already exposed P3 tape. -/
theorem path_incoming_true_drift {mask : HubPlacement v g→Fin v→Bool}
    (same : A.mask=mask) (y : Fin v) (η G I : Rat) (G0 : 0≤G)
    (z0 : 0≤M.ζ) (face : ∀ x z,Box (A.profile x z) G)
    (pinCap : ∀ h∈H,h.pins≤v)
    (obs : Box (scoreOf ((A.incomingColumn D degree tag y).late P M.d M.k M.ω) M.σ-
      (A.incomingColumn D degree tag y).Estimate P) η)
    (cap : A.incomingIdeal y≤I) (fee0 : 0≤M.pathIncomingFee D y η G I) :
    A.incomingIdeal y-M.pathIncomingFee D y η G I≤
      (M.namedStock same).fixedDrift (fun _ _=>1) y := by
  let Q := BulkHubOffer.incomingGuardFee M.old M.sk M.Z M.radius D G y
  let L := η*(v:Rat)+(H.length:Rat)/((2^P.rounds:Nat):Rat)
  have o := (M.path_incoming_observed D degree tag y η obs).1
  change -L≤(H.map (fun h=>BulkWinner.occupied P M.d M.k M.ω h y)).sum-(1+M.ζ)*A.incomingMasked y at o
  have selected : (1+M.ζ)*A.incomingMasked y-L≤(H.map (fun h=>BulkWinner.occupied P M.d M.k M.ω h y)).sum := by grind
  have debit := (A.incoming_mask_loss M.old M.sk M.Z M.radius D degree y M.mask G G0 face pinCap).2
  change A.incomingIdeal y-A.incomingMasked y≤Q at debit
  have shown : A.incomingIdeal y-Q≤A.incomingMasked y := by grind
  have limit h (hm : h∈H) :
      ((nativeHubSelectedCopies P.bank P.rounds M.d M.k M.ω h).length:Rat)≤(1+2*M.ζ)*(h.pins:Rat) := by
    rw [native_hub_selected_copies_length]
    have hp := Rat.natCast_pos.mpr (A.active h hm)
    have r := Rat.mul_le_mul_of_nonneg_right (M.upper h hm) (Rat.le_of_lt hp)
    have eq (n : Rat) : (h.pins:Rat)⁻¹*n*(h.pins:Rat)=n := by
      rw [Rat.mul_comm ((h.pins:Rat)⁻¹) n,Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt hp),Rat.mul_one]
    rw [eq] at r
    exact r
  let S := M.stock.fixedDrift (fun _ _=>1) y
  have bound := A.paid_incoming_lower M.d M.k M.ω M.quota y M.ζ z0 S L Q 0 I selected
    shown cap (show S-0≤S by grind) limit (by simpa only [Rat.mul_zero,Rat.add_zero,pathIncomingFee,Q,L] using fee0)
  have exactBank : (M.namedStock same).fixedDrift (fun _ _=>1) y=S := by
    unfold FrozenHubCopies.fixedDrift S
    congr 1
  rw [exactBank]
  simpa only [Rat.mul_zero,Rat.add_zero,pathIncomingFee,Q,L] using bound

theorem path_incoming_canonical_margin (L C j : Nat) (C0 : 0<C)
    (G δ e ε : Rat) (G0 : 0≤G) (ζ0 : 0<M.ζ) (δ0 : 0≤δ) (e0 : 0≤e) (ε0 : 0<ε)
    (room : ∀ y,hostPinLoad H y≤v) (low : ∀ h∈H,v≤L*h.pins)
    (bits : (L:Rat)≤M.ζ/4*((2^P.rounds:Nat):Rat))
    (large : bulkGuardCutoff (5*C^2) (2*j) G M.ζ≤v)
    (poly : let z := C*(v.log2.log2+1)^j
      D+1≤2^z ∧ M.radius≤z ∧ M.Z.length*D≤2^z ∧
      (∀ y,(oldNeighbors M.old y).length≤2^z) ∧
      ∀ y,(PinColumnGuard.skeletonRows M.sk y).length≤2^z)
    (feeBudget : 3*δ+P.bank.scale*A.upper*e+M.ζ*(G+1/2)≤ε)
    (integer : ε⁻¹≤(v:Rat)) (y : Fin v) :
    let η := 3*δ+(A.incomingColumn D degree tag y).cost P*e
    let f := M.pathIncomingFee D y η G (G*(v:Rat))
    0≤f ∧ (0<A.incomingTarget ε y→
      (A.incomingTarget ε y:Rat)+ε*(v:Rat)+f≤A.incomingIdeal y) :=
  A.incoming_uniform_margin D L C j C0 degree tag M.old M.sk M.Z M.radius G M.ζ δ e ε
    G0 ζ0 δ0 e0 ε0 room low bits large poly feeBudget integer y

end BHPT.AtomPrep.PinMerge.BulkSelection
