module
public import BHPT.PathCaseAPairPrepaid
public import BHPT.PathCaseAPairDeterministic

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble PinColor Decomp AtomDecomposition FamilyAnchorState NativeAnchorRun BulkSnapshot
open PinSample FrozenHubCopies
variable {v g c K : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}
    (H : BulkBoard R v c) (P : NativeAnchorPaint v g c)
    (X : U.Scaffold v) {Z : List (Fin v)} {r₀ : Nat}
    (A : FrozenHubCopies X.hub (X.actualPinPool Z r₀))
    (S : SeatPlan R v) (seat : H.before=S)
    {home : List (HubPlacement v g)} {r : Nat}
    (Q : BulkGround (rosterHome home) r) (B : BulkPaint v g c) (I : BulkInk c)
    (st : BulkStatus v g) (σ : BulkTape v g c)
    (homes : home=H.bank.roster) (rad : r=H.reach) (banned : Q.banned=H.ground.banned)
    (paint : B=H.paint) (ink : I=H.ink) (status : st=H.status) (tape : σ=H.tape)

include homes rad banned paint ink status tape seat in
theorem path_projection_same_paint (f : Edge v) :
    H.pathPaidProjection P X A f=S.oldEstimate Q B I st σ ((aux P).tags st σ) X A f := by
  subst home r B I st σ S
  have eq : Q=H.ground := by
    have f : ∀ u t : BulkGround (rosterHome H.bank.roster) H.reach,u.banned=t.banned→u=t := by
      rintro ⟨a,b,c⟩ ⟨u,v,w⟩ eq
      cases eq
      rfl
    exact f _ _ banned
  subst Q
  rfl

variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat}
    {good : U.Sound} {A₀ : NativeAnchorState U v O E} {W : List (Fin g)} {tr : Trace v}
    (N : NativeAnchorRun good p A₀ W)

include homes rad banned paint ink status tape seat in
theorem path_native_arrival_mean (f : Edge v)
    {paid initial η τ : Rat}
    (first : (v:Rat)*H.pathArrivalMean N f tr≤H.pathPaidArrivalBank P A₀ f+paid)
    (old : H.pathPaidArrivalBank P A₀ f≤H.pathPaidProjection P X A f+initial)
    {pred : Rat} (budget : pred+paid+initial+(v:Rat)*τ≤(v:Rat)^2*η)
    (det : S.oldEstimate Q B I st σ ((aux P).tags st σ) X A f-S.pairTarget f≤pred) :
    (v:Rat)*H.pathArrivalMean N f tr-H.before.pairTarget f≤(v:Rat)^2*η-(v:Rat)*τ := by
  rw [H.path_projection_same_paint P X A S seat Q B I st σ homes rad banned paint ink status tape f] at old
  rw [seat]
  grind

end BHPT.AtomPrep.PinMerge.BulkBoard
