module
public import BHPT.PathCaseAPairColorUnion
public import BHPT.PathCaseAPairActualUpper

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary PinColor BulkPattern Decomp AtomDecomposition
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c) (M : B.Changes)
    {home : List (HubPlacement v g)} {r : Nat} (Q : BulkGround (rosterHome home) r)
    (P : BulkPaint v g c) (I : BulkInk c)
    (seat : SeatPlan R v) (mark : Fin D.jobs.length→Nat→Bool)
    (homes : home=B.bank.roster) (rad : r=B.reach) (banned : Q.banned=B.ground.banned)
    (paint : P=B.paint) (ink : I=B.ink) (source : seat=B.readSeat)
    (tag : ∀ a x,mark a x=(M a).marked x)
    {ρ A : Rat} (supply : InkSupply P I Q ρ) (ρ0 : 0<ρ) (A0 : 0≤A) (v0 : 0<v)
    (size : ∀ i y z,seat.pathPairInterior mark i y z≤A*(v:Rat))
    (d : Nat) (keep : BulkKeep v g) (ω : PlanAddress (bulkPlanSize B.paint keep)→Bool)
    (σ : BulkTape v g c) (tape : σ=B.tape) {δ e : Rat}

include homes rad banned paint ink source tag tape in
/-- Every read is transported from the same static pre-M marked menu;
no post-selection physical normalization row is enrolled or resampled. -/
theorem path_interior_registered_actual
    (actual : ∀ L∈PathInteriorProbe.menu Q P I seat mark supply ρ0 A0 v0 size,
      L.Read B.paint d keep ω σ δ e)
    (H : InkSupply B.paint B.ink B.ground ρ)
    (cap : ∀ i y z,B.readSeat.pathPairInterior (fun a x=>(M a).marked x) i y z≤A*(v:Rat)) :
    ∀ L∈PathInteriorProbe.menu B.ground B.paint B.ink B.readSeat (fun a x=>(M a).marked x) H ρ0 A0 v0 cap,
      L.Read B.paint d keep ω B.tape δ e := by
  have same : mark=(fun a x=>(M a).marked x) := funext fun a=>funext (tag a)
  subst home r P I seat mark σ
  have eq : Q=B.ground := by
    have f : ∀ u t : BulkGround (rosterHome B.bank.roster) B.reach,u.banned=t.banned→u=t := by
      rintro ⟨a,b,c⟩ ⟨u,v,w⟩ eq
      cases eq
      rfl
    exact f _ _ banned
  subst Q
  exact actual

end BHPT.AtomPrep.PinMerge.BulkBoard
