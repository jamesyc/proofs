module
public import BHPT.TerminalDegreeFinish
public import BHPT.TerminalPinDegree

@[expose] public section

namespace BHPT.TerminalMoments
open Binary Coins Nibble AtomPrep AtomPrep.PinMerge
variable {v g : Nat} {B : NativeBank v g} {C : SColorScale}

theorem continuous_row_stock (H : List (HubPlacement v g)) {n A : Nat} {δ L : Rat}
    (order : v=2*n+1) (v0 : 0<v) (n0 : 0<n)
    (J : RosterJointBook H n A δ L (rosterLoadProfile H n v0))
    (T : SColorTargets B C) (rem : T.remainder=J.residual) (y : Fin v) :
    idealPinDegree H J.pin.O y+
        ((v-1:Nat):Rat)*(v:Rat)⁻¹*(C.stock*anchorSum (T.ideal y))=((v-1:Nat):Rat) := by
  have stock := pin_and_residual_stock H order v0 n0 J y
  have e : C.stock*anchorSum (T.ideal y)=anchorSum (J.residual y) := by
    unfold anchorSum
    rw [←rat_sum_map_scale]
    apply congrArg List.sum
    apply List.map_congr_left
    intro z _
    unfold SColorTargets.ideal
    rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt (SColorTargets.stock_pos (C:=C))),rem]
  rwa [e]

/-- Exact G-to-H deterministic transfer. The row is compared on
one physical ledger, using only lower counts for paid ordinary
and pin edges, and the signed reading of the actual reserve paint. -/
theorem residual_upper_joined {g K : Nat} {F : Family g} {D U : AtomDecomposition F K}
    (A : U.Scaffold v) {Z : List (Fin v)} {r : Nat}
    (O : ActualHubAllocation A.hub (A.actualPinPool Z r))
    (I : D.Installed v) (anchors : ∀ i,(D i).anchors=(U i).anchors)
    (same : ∀ i,∀ x∈(U i).old,I.label i x=A.oldLabel O i x)
    (W : PaidOrdinaryAtoms I.templates) (R₀ : Graph v)
    {B : NativeBank v g} (T : SColorTargets B C) {n E : Nat} {δ L : Rat}
    (order : v=2*n+1) (v0 : 0<v) (n0 : 0<n)
    (J : RosterJointBook A.hub n E δ L (rosterLoadProfile A.hub n v0))
    (rem : T.remainder=J.residual) (y : Fin v)
    (pinFee ordinaryFee printedFee : Rat) (cap : Nat)
    (pin : idealPinDegree A.hub J.pin.O y-pinFee≤((hostPinLoad A.hub y+O.incomingDegree y:Nat):Rat))
    (ordinary : ((v-1:Nat):Rat)*(v:Rat)⁻¹*((C.stock-C.leaf)*anchorSum (T.ideal y))-ordinaryFee≤
      (count (W.choices.flatMap AtomChoice.edges) (fun e=>backupTouches e y):Rat))
    (printed : C.leaf*anchorSum (T.ideal y)-printedFee≤(R₀.degree y:Rat))
    (totalFee : pinFee+ordinaryFee+printedFee≤(cap:Rat)) :
    (Leaf.paidResidual (I.layout.frame W)).degree y≤R₀.degree y+cap := by
  let f := ((v-1:Nat):Rat)*(v:Rat)⁻¹
  let u := anchorSum (T.ideal y)
  have flu : f≤1 := by
    have a := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (Nat.sub_le v 1))
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))
    rwa [Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))] at a
  have u0 : 0≤u := sum_nonneg _ _ (fun z _=>Rat.le_trans (Rat.le_of_lt C.δ0) (T.ideal_floor y z))
  have l0 : 0≤C.leaf := by have a := C.term0; have b := C.ε0; grind
  have m := Rat.mul_le_mul_of_nonneg_right flu (Rat.mul_nonneg l0 u0)
  rw [Rat.one_mul] at m
  have raw : f*(C.leaf*u)-printedFee≤(R₀.degree y:Rat) := by
    change C.leaf*u-printedFee≤_ at printed
    exact Rat.le_trans (by grind) printed
  have p := Rat.natCast_le_natCast.mpr (A.pin_and_ordinary_paid O I anchors same W y)
  simp only [Rat.natCast_add] at p
  simp only [Rat.natCast_add] at pin
  change f*((C.stock-C.leaf)*u)-ordinaryFee≤_ at ordinary
  have spent : idealPinDegree A.hub J.pin.O y+f*((C.stock-C.leaf)*u)-(pinFee+ordinaryFee)≤
      ((Leaf.spentGraph (I.layout.frame W)).degree y:Rat) := by grind
  have t := continuous_row_stock A.hub order v0 n0 J T rem y
  change idealPinDegree A.hub J.pin.O y+f*(C.stock*u)=_ at t
  exact Leaf.residual_upper_from_measured_rows _ R₀ y
    (idealPinDegree A.hub J.pin.O y+f*((C.stock-C.leaf)*u)) (f*(C.leaf*u))
    (pinFee+ordinaryFee) printedFee cap spent raw (by grind) totalFee

end BHPT.TerminalMoments
