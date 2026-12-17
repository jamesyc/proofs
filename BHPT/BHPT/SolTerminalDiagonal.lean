module
public import BHPT.SolSettledOrdinaryRows
public import BHPT.SolSettledSurvival
public import BHPT.SolMarkedWitness

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Binary Coins Nibble PinMerge PinColor TerminalMoments PinSample
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    (J : TipBook R A n) (T : SColorTargets B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)

theorem witness_merge_fee (keep : BulkKeep v g) (y z : Fin v) (away : z≠y)
    (guests : g≤2*v) {e : Rat} (e0 : 0≤e) :
    let W := J.ordinaryWitnessColumn T t scale protect y z away
    (W.activeCount keep:Rat)*(W.cap*e)≤(markedSlotNormalizer C:Rat)*e := by
  intro W
  have q : W.activeCount keep≤g := by
    unfold MarkedSlotColumn.activeCount
    exact Nat.le_trans (List.length_filter_le _ _) (by simp only [List.length_finRange,Nat.le_refl])
  let a := C.κ/20
  have a0 : 0<a := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
  have aI := Rat.le_of_lt (Rat.inv_pos.mpr a0)
  have vR := Rat.natCast_pos.mpr J.v0
  have cap0 : 0≤W.cap := Rat.mul_nonneg (Rat.mul_nonneg (by decide) aI)
    (Rat.le_of_lt (Rat.inv_pos.mpr vR))
  have ceiling : 4*a⁻¹≤(markedSlotNormalizer C:Rat) :=
    (natCeil_between _ (Rat.mul_nonneg (by decide) aI)).1
  have exactCap : (v:Rat)*W.cap=2*a⁻¹ := by
    change (v:Rat)*(2*a⁻¹*(v:Rat)⁻¹)=_
    have h := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt vR)
    grind
  have m := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (Nat.le_trans q guests)) cap0
  simp only [Rat.natCast_mul,Rat.natCast_ofNat,Rat.mul_assoc,exactCap] at m
  have h := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans m (show 2*(2*a⁻¹)≤(markedSlotNormalizer C:Rat) by rw [←Rat.mul_assoc,show (2:Rat)*2=4 by change ((2:Nat):Rat)*((2:Nat):Rat)=((4:Nat):Rat); rw [←Rat.natCast_mul]]; exact ceiling)) e0
  simpa only [Rat.mul_assoc] using h

end BHPT.AtomPrep.AtomDecomposition.TipBook

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Binary Coins Nibble PinMerge PinColor TerminalMoments PinSample
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B₀ : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B₀ C)
    (I : D.Installed v) {Z : List (Fin v)} {r : Nat}
    (B : FrozenHubCopies A.hub (A.actualPinPool Z r))
    {L : List (List B.Copy)} (paid : Joint B.stock L)
    (W : PaidOrdinaryAtoms (R.table I.label I.slotOK I.edgeOK))
    (P : BulkPaint v g 5) (st : BulkStatus v g) (σ : BulkTape v g 5)

include T in
/-- The first (J) inequality for the same realized paid frame. Each
orientation uses its own signed marked row and protected recipient
slot; only the scaffold occupied list can erase a protected slot. -/
theorem actual_diagonal_from_stock
    (bits : ∀ u,(st u).protectedBit= !(B.keep u))
    (terminal : ∀ u,(P.stock u).terminal=1)
    (survive : ProtectedSurvival (notTerminal P.stock st σ)
      (Leaf.paidResidual (I.layout.frame (R.pay W))) (Leaf.unpaidSeats (I.layout.frame (R.pay W))))
    (mask : ∀ i,survive.masked i⊆A.occupied i)
    (agree : ∀ i,∀ x∈(U i).old,I.label i x=A.oldLabel (B.allocation paid) i x)
    (c uPin eOrd : Rat)
    (measure : ∀ y z,
      let V := protectedSurvey (D:=D) B.keep y z (fun _=>1)
        (fun _=>⟨by decide,Rat.le_refl⟩) C.ρ
      B.fixedDrift (J.pinMarkWeight B.keep z) y-uPin*(v:Rat)-1<
        J.route.pinned (B.allocation paid) V.q)
    (center : ∀ y z,z≠y→J.pinGoal (jMean D C.ρ y)-uPin*(v:Rat)≤
      B.fixedDrift (J.pinMarkWeight B.keep z) y)
    (ordinary : ∀ y z,z≠y→
      let V := protectedSurvey (D:=D) B.keep y z (fun _=>1)
        (fun _=>⟨by decide,Rat.le_refl⟩) C.ρ
      Box (J.route.matched R I W V.q-J.atomGoal V.f) (eOrd*(v:Rat)))
    (room : c*(v:Rat)+(A.columnCap:Rat)+(uPin*(v:Rat)+uPin*(v:Rat)+1)+eOrd*(v:Rat)≤
      C.leaf*J.b*C.ρ/3*(v:Rat)) :
    ∀ t : EdgeTag v,c*(v:Rat)≤
      ((guestsAt (Leaf.requests (I.layout.frame (R.pay W)))
        (Leaf.reservedSeats (I.layout.frame (R.pay W)) (rawTerminalSlots P st σ 1)) t).length:Rat) := by
  intro t
  have away : t.arc.2≠t.arc.1 := (directed_loopless t.1 t.2).symm
  let H := survive.for_initial_keep (I.layout.frame (R.pay W)) P st σ 1 terminal B.keep bits
  exact T.paid_diagonal_of_marked_reads I B paid W C.ρ c uPin (uPin*(v:Rat)) (eOrd*(v:Rat))
    C.ρ0 agree H mask t (measure t.arc.1 t.arc.2)
    (center t.arc.1 t.arc.2 away) (ordinary t.arc.1 t.arc.2 away) room

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
