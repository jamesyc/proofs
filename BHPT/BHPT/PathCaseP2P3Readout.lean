module
public import BHPT.PathCaseP2MarkedCensus
public import BHPT.PathCaseMarked
public import BHPT.PathCaseP3MarkedMean

@[expose] public section

/-! On the actual normalized matching table, the P3 weighted mean
is the aggregation of the P2 marked slot estimates. The original
normal-color price is not replaced by a freely calibrated number. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp PathCase PinColor
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c) (M : B.Changes)

namespace BulkBoard

theorem weighted_marked_mean (live : B.Current M) (loose : ∀ a,(B.cell a).Loose (M a))
    (L : List (Fin g×Fin v)) (nd : L.Nodup) (weight : Fin g→Fin v→Rat) :
    let A := B.policyAt M false
    let w := slotWatch L nd (B.tagged M) weight
    let same := A.live B.status B.tape
    let p := A.normalized B.status B.tape
    let c (z : Fin g×Fin v) := slotFactor B.paint B.status B.tape B.ink.ordinarySlot z.1 z.2
    let cap (z : Fin g×Fin v) := roleError K B.amp B.floor B.δ B.error B.ε B.μ*B.markedNominal M z.1 +
      (c z).abs*B.markedOmitted M z.1 z.2
    Box ((v:Rat)*w.mean same p -
      (L.map fun z=>weight z.1 z.2*c z*B.markedNominal M z.1).sum)
      (L.map fun z=>(weight z.1 z.2).abs*cap z).sum := by
  dsimp only
  rw [slotWatch_mean,←rat_sum_map_scale,←rat_sum_map_sub]
  apply sum_box
  intro z _
  have b := B.marked_live_nominal M live loose z.1 z.2
  dsimp only at b
  have d := (Box.abs_self (weight z.1 z.2)).mul b
  change Box (weight z.1 z.2*_) _ at d
  let A := B.policyAt M false
  let o := A.observed B.status B.tape (markedSlot (B.tagged M) z.1 z.2)
  let c := slotFactor B.paint B.status B.tape B.ink.ordinarySlot z.1 z.2
  let w := weight z.1 z.2
  change Box ((v:Rat)*(w*o)-w*c*B.markedNominal M z.1) _
  change Box (w*((v:Rat)*o-c*B.markedNominal M z.1)) _ at d
  rw [show w*((v:Rat)*o-c*B.markedNominal M z.1)=
    (v:Rat)*(w*o)-w*c*B.markedNominal M z.1 by grind] at d
  exact d

end BulkBoard

theorem normal_slot_density_calibrated (P : BulkPaint v g c) (q ρ : Rat)
    (p : P.keepRate=PathCase.RawThin.keepLaw q ρ) (i : Fin g) (y : Fin v) (ink : Fin c)
    (pv : (P.stock (guestSlotPort i y)).protMass=1-PathCase.RawThin.keepLaw q ρ (guestSlotPort i y))
    (iv : (P.stock (guestSlotPort i y)).idealVacant=
      nativeDyadicVacancyShore P.bank P.rounds (1-q) (1-ρ) (guestSlotPort i y)) :
    P.density (guestSlotPort i y,ink)=(P.stock (guestSlotPort i y)).wanted ink := by
  unfold BulkPaint.density
  rw [p]
  have h : PathCase.RawThin.keepLaw q ρ (v:=v) (g:=g)=shoreKeep (1-q) (1-ρ) := rfl
  rw [h] at pv ⊢
  exact prepared_color_raw_mean_shore P.bank P.rounds (1-q) (1-ρ) _ _ pv iv ink

end BHPT.AtomPrep.PinMerge
