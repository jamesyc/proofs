module
public import BHPT.SolMarkedPinRejoin

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Binary Coins Nibble PinMerge PinSample TerminalMoments PinColor
variable {g v K n c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} (J : TipBook R A n)
    {P : BulkPaint v g c} (O : BulkHubOffer P A.hub)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence A.hub x).length≤D₀)
    (tag : Fin c) (y z : Fin v) (M : BulkSelection O)

noncomputable def markedPinDebit (δ e G I : Rat) :=
  (1+M.ζ)*BulkHubOffer.incomingGuardFee M.old M.sk M.Z M.radius D₀ G y+
  ((v:Rat)*(3*δ+(J.registeredMarkPin O D₀ degree tag y z).column.cost P*e)+
     (A.hub.length:Rat)/((2^P.rounds:Nat):Rat))+M.ζ*I

/-- A measured lower bound on the weighted ordered-injection mean at
the actual old pin parent sites. The catalogue was frozen before the
protection bits. Guard, merge and dyadic losses remain separate. -/
theorem marked_fixed_drift_actual {mask : HubPlacement v g→Fin v→Bool} (same : O.mask=mask)
    (aligned : M.p=M.q) (ζ0 : 0≤M.ζ) (away : z≠y)
    (profile : O.profile=J.book.pin.O)
    (G I : Rat) (G0 : 0≤G) (I0 : 0≤I)
    (Ibound : J.pinGoal (jMean D (1-M.p) y)≤I)
    (face : ∀ x y,Box (O.profile x y) G) (pinCap : ∀ h∈A.hub,h.pins≤v)
    (s lo e δ : Rat) (δ0 : 0≤δ) (s0 : 0≤s) (s1 : s≤1) (lo0 : 0≤lo)
    (low : lo≤((1:Rat)/2)*(s-2*s^(M.d+1))) (e0 : 0≤e)
    (gain : 1-e≤((2^P.rounds:Nat):Rat)*lo^P.rounds)
    (seen : ∀ V∈J.registeredMarkPinSheet O D₀ degree tag,
      GoodRead (allNativePorts v g) P.keepRate δ M.k (V.outer P) ∧
      GoodRead (planAddresses (bulkPlanSize P M.k) P.rounds) (planProb s) δ M.ω (V.middle P M.d M.k) ∧
      GoodRead (colorTapeAddresses P.stock (allNativePorts v g)) (colorTapeProb P.stock) δ M.σ
        (V.late P M.d M.k M.ω)) :
    J.pinGoal (jMean D (1-M.p) y)-J.markedPinDebit O D₀ degree tag y z M δ e G I ≤
      (M.namedStock same).fixedDrift (J.pinMarkWeight M.k z) y := by
  let C := J.registeredMarkPin O D₀ degree tag y z
  let L := 3*δ+C.column.cost P*e
  let fee := BulkHubOffer.incomingGuardFee M.old M.sk M.Z M.radius D₀ G y
  let mesh := (A.hub.length:Rat)/((2^P.rounds:Nat):Rat)
  have kp : P.keepRate=fun _=>M.p := by
    have a := M.keep
    rw [←aligned] at a
    rw [a]
    funext u
    cases u <;> rfl
  have kpp : P.keepRate=shoreKeep M.p M.p := by rw [M.keep,aligned]
  have sM : P.bank.scale=inflation M.p M.ζ := by
    have a := M.scale
    rw [←aligned] at a
    exact a
  have got := seen _ (J.registered_mark_pin_mem O D₀ degree tag away)
  have m := J.paid_marked_observation O D₀ degree tag y z M M.d M.p M.p kpp away
    s lo e δ s0 s1 lo0 low e0 gain got.1 got.2.1 got.2.2
  have rounded := J.marked_ideal_rounded O D₀ degree tag y z M.p M.ζ kp M.p0 M.p1 M.z sM
  have v0 := Rat.natCast_pos.mpr O.order
  have boxv : Box (v:Rat) (v:Rat) := ⟨by have h := Rat.le_of_lt v0; grind,Rat.le_refl⟩
  have q := (m.add rounded).mul boxv
  let obsCol := ((J.markedPinPrice O M.k z).column O.order O.unique D₀ degree tag y)
  let observed := (v:Rat)*scoreOf (obsCol.late P M.d M.k M.ω) M.σ
  have db : Box (observed-(1+M.ζ)*J.guardedMarkPin O y z (1-M.p))
      ((v:Rat)*L+mesh) := by
    have inv := Rat.inv_mul_cancel _ (Rat.ne_of_gt v0)
    dsimp only [observed,L,mesh,C,obsCol]
    simp only [Rat.div_def,Rat.one_mul] at q ⊢
    exact ⟨by have a := q.1; grind,by have a := q.2; grind⟩
  have fee0 : 0≤fee := Rat.mul_nonneg G0 Rat.natCast_nonneg
  have L0 : 0≤L := by
    have cost : 0≤C.column.cost P := by
      unfold BulkColumn.cost
      apply sum_nonneg
      intro i _
      have ap := BulkWire.allow_nonneg P (BulkWinner.wire (A.hub.get i) y tag)
      change 0≤(C.column.coeff i).abs*(1:Rat)*
        (BulkWire.allow P (BulkWinner.wire (A.hub.get i) y tag)*1)
      exact Rat.mul_nonneg (Rat.mul_nonneg Rat.abs_nonneg (by decide)) (Rat.mul_nonneg ap (by decide))
    exact Rat.add_nonneg (Rat.mul_nonneg (by decide) δ0) (Rat.mul_nonneg cost e0)
  have mesh0 : 0≤mesh := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt
    (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.pow_pos (by decide : 0<2)))))
  have guard := J.pin_guarded_loss O M.old M.sk M.Z M.radius D₀ degree M.mask profile (1-M.p) G
    (by grind [M.p1]) (by have k := M.p0; grind) G0 face pinCap y z
  apply J.marked_drift_lower_of_nominal O M same D₀ degree tag y z (1-M.p) fee ((v:Rat)*L+mesh) I
    fee0 (Rat.add_nonneg (Rat.mul_nonneg Rat.natCast_nonneg L0) mesh0) I0 ζ0 Ibound
  have b := Rat.mul_le_mul_of_nonneg_left guard.2 M.z
  have h := db.1
  change _≤observed
  grind

end BHPT.AtomPrep.AtomDecomposition.TipBook
