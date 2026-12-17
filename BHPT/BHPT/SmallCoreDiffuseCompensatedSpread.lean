module
public import BHPT.SmallCoreDiffuseConservation
public import BHPT.SmallCoreDiffuseCompensation

@[expose] public section

/-! The ordinary placement and measured sample need no separate final
oscillation estimates: their deterministic references cancel at each
physical host. Only the other good sites require a within-cell bound. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure
open Weighted Weighted.Hybrid Weighted.Hybrid.TinyTape TinyMeans
open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells MaskGram
variable {F : Family b} {ρ : Rat} {C : Prepared F (exactMean F) ρ} {T R : Nat}
variable (A : Plan C 21 T R) (ip : (i : Fin b)→Fin (F i).order→Fin 21)
variable {Q : SampleFactorial.PoolLayout b 21} {X E : Ledger F 3} {st : List (Fin b)}
variable (sample : Trace Q (.owners C.owners)
      (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (shape : Q.poolOf=label) (large : 462≤b)
    (t0 : 0<exactMean F) (T0 : 0<T) (ρtiny : ρ≤(1:Rat)/2000)
    (core : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (joint : A.JointPools ip)
include sample shape large t0 T0 ρtiny core tip joint

noncomputable def selectedTilt : TiltFamily b :=
  A.measuredOrdinaryTilt sample shape large t0 T0 ρtiny core tip
    (A.ordinaryMean ip) (fun j => (joint.1 j).1)

theorem selected_rejoins (x : Fin b) :
    (A.selectedTilt ip sample shape large t0 T0 ρtiny core tip joint).weight x *
      A.ordinaryCellMean ip (label x) * exactMean F + (X.usage 1 x:Rat) =
    A.ordinaryMean ip (label x) + sampledMean 1 A.tasks 1 (label x) := by
  have rel := A.measured_tilt_rejoins sample shape large t0 T0 ρtiny core tip
    (A.ordinaryMean ip) (fun j => (joint.1 j).1) (label x) (localIndex x)
  have point : location b (label x) (localIndex x) = x := by
    apply Fin.ext
    change 21*(x.val/21)+x.val%21=x.val
    omega
  rw [TiltFamily.weight_exact _ _ _ rfl,Rat.mul_assoc,ordinaryCellMean,
    Rat.div_mul_cancel (Rat.ne_of_gt t0),Rat.mul_comm]
  unfold sampledLoad at rel
  simpa only [selectedTilt,Fin.cast_refl,point,Rat.natCast_ofNat,Rat.div_def,show (1:Rat)⁻¹=1 by decide +kernel,
    Rat.mul_one] using! rel

omit sample shape large t0 T0 ρtiny core tip joint in
private theorem oscillation {a b c d e f g h u t q z m : Rat}
    (left : a*t+b=m) (right : c*t+d=m) (hi : e<(a+q+z)*t) (lo : (c-q-z)*t<f)
    (other : g≤h+u) : b+e+g≤d+f+h+(u+2*(q+z)*t) := by grind

def priceSpread (R : Nat) (t z v : Rat) : Rat :=
  v + 2*(12500*outlierScale R+z)*t

theorem compensated_spread {z v : Rat}
    (bounds : A.OrdinaryBands ip (A.selectedTilt ip sample shape large t0 T0 ρtiny core tip joint) z E)
    (other : CellSpread (fun x => (A.goodBook E (A.postTasks ip) A.otherFlag x:Rat)) v) :
    CellSpread (A.largeBills ip X E) (priceSpread R (exactMean F) z v) := by
  intro x y same
  have left := A.selected_rejoins ip sample shape large t0 T0 ρtiny core tip joint x
  have right := A.selected_rejoins ip sample shape large t0 T0 ρtiny core tip joint y
  exact oscillation left (right.trans (by rw [same])) (bounds.higher x) (bounds.lower y) (other x y same)

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
