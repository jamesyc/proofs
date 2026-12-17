module
public import BHPT.PathCaseAPaintRead
public import BHPT.AtomStockPaintP

@[expose] public section

/-! The weighted P degree observer is an ordinary Y column of the
existing P3 sampler, not a new favorable draw or an endpoint probe.
All the weights are frozen before the raw protection tape. -/
namespace BHPT.AtomPrep.PinMerge.PColorTargets
open Coins Nibble PinColor
variable {v g : Nat} {B : NativeBank v g} {C : PColorScale} (T : PColorTargets B C)

theorem path_degree_slot_floor (n : Nat) (scale : B.scale=inflationPair C.physicalKeep C.slotKeep C.ζ)
    (i : Fin g) (y : Fin v) :
    C.κ/20≤(T.bulkPaint n scale).density (guestSlotPort i y,SColorScale.ink.ordinarySlot) := by
  rw [T.color_density,T.slot_colors]
  change C.κ/20≤T.ordinary i y+C.κ/20
  have h := T.ordinary_nonneg i y
  grind

end BHPT.AtomPrep.PinMerge.PColorTargets

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble PinColor AtomDecomposition
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c) (M : B.Changes)

theorem path_degree_same_p3_read
    (S : SeatPlan R v) (mark : Fin D.jobs.length→Nat→Bool)
    (same : ∀ a x,B.tagged M a x=mark a x.val)
    (rate : B.p=S.p) (laws : ∀ a,(B.cell a).source=S.law a)
    (p : Rat) (p0 : 0≤p)
    (caps : ∀ y i,Box (S.pathDegreeCoefficient mark B.paint B.ink.ordinarySlot B.sparse B.bank.roster B.reach y i) p)
    (Y : List (BulkColumn v g c))
    (registered : S.pathDegreeColumns mark B.paint B.ink.ordinarySlot B.sparse B.bank.roster B.reach p p0 caps⊆Y)
    (d : Nat) (keep : BulkKeep v g) (ω : PlanAddress (bulkPlanSize B.paint keep)→Bool)
    (status : B.status=(fun a => B.paint.bank.portState B.paint.rounds d keep a ω))
    (stock : ∀ i y,0<B.paint.density (guestSlotPort i y,B.ink.ordinarySlot))
    (δ e : Rat) (e0 : 0≤e) (m : Rat) (fit : (g:Rat)*p≤m)
    (read : ∀ X∈Y,Box (scoreOf (X.late B.paint d keep ω) B.tape-X.Estimate B.paint)
      (3*δ+X.cost B.paint*e)) (y : Fin v) :
    Box (B.pathTwoPartPlan M y-(B.pathOrdinaryNominal M y-B.pathDegreeErase M y))
      (((v:Rat)*(v:Rat))*(3*δ+m*e)) := by
  let c := B.path_coeff_fixed M mark same S rate laws y
  let cap : ∀ i,Box (B.pathDegreeCoeff M y i) p := fun i => c ▸ caps y i
  let X := B.pathDegreeObserver M y p p0 cap
  have mx : X∈Y := registered (B.path_degree_registered M mark same S rate laws y p p0 caps)
  have pay := read X mx
  have bound := BulkColumn.weighted_slot_cost y B.ink.ordinarySlot (B.pathDegreeCoeff M y)
    p p0 cap B.paint m fit
  have e' := Rat.mul_le_mul_of_nonneg_right bound e0
  refine B.path_degree_slot_error M y p p0 cap d keep ω status (fun i=>stock i y) _ (pay.weaken ?_)
  exact rat_add_le Rat.le_refl e'

end BHPT.AtomPrep.PinMerge.BulkBoard
