module
public import BHPT.PhysicalPressureSettlement
public import BHPT.TerminalOrdinaryFullBill

@[expose] public section

/-! Ordinary degree lower bill on the literal matched program.
One signed primary-source comparison remains separate from all actual
occupancy, census, measured degree and paint readings. -/
namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Coins Nibble FamilyAnchorState Binary TerminalMoments
variable {v g K n w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} {J : TipBook R X n}
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r : Nat) {p : Rat} {good : D.Sound}
    {A P : NativeAnchorState D v O E} {W : List (Fin g)}
    (run : NativeAnchorRun good p A W) {hist : Trace v} (reach : run.Reaches P hist)
    (empty : ∀ i,(A.cur.A i).1=0)
    (gfar : P.cur.GuestFar) (home : P.cur.S.fixedHubs=X.hub)
    (rad : r≤P.cur.S.radius)
    {L : Fin g→Nat} (cost : D.Costed w v L)
    (D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (st : BulkStatus v g) (σ : BulkTape v g 5) (δ e ε μ : Rat)
    (win : BulkWindow (publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
      st σ δ e ε μ)


open BulkBoard Decomp
local notation "G" => (provisionalPressureBoard T t scale protect r run reach empty gfar home rad
      cost D₀ b α α1 rate cap thin st σ δ e ε μ win)

set_option maxHeartbeats 2000000 in
theorem settled_measured_lower (within : ∀ i,(F i).order≤v) (amp gain : Nat)
    (gain0 : 0<gain) (bound : α≤(amp:Rat))
    (size : 3*gain*amp*((X.bound.fixedDegree+1)^r+X.columnCap)≤v)
    {η toll : Rat} {k : Nat}
    (complete : PaidOrdinaryAtoms (settledTable (R:=R) run reach))
    (census : ∀ i y,((G).degreeReport i y).Banked toll)
    (capture : U.SmallCapture (G).radius k (G).label)
    (color : ∀ y,(G).uncoloredDegree y-(G).degreeErase y-((v:Rat)*(v:Rat))*
        (3*δ+(6*α/C.jointFloor)*e)≤(G).incidentPlan y)
    (paid : ∀ y,Box ((count (complete.choices.flatMap AtomChoice.edges) (fun f=>backupTouches f y):Rat)-
        (((G).contacts y:Rat)+(BulkProgram.ordinaryDegreeWatch (G).job y).mean
          ((G).program.live st σ) ((G).program.normalized st σ))) (η*(v:Rat)))
    (fee : Rat) (source : ∀ y,(G).sourcePlan (fun _=>1) y/(v:Rat)-fee≤(G).primaryCount y)
    (y : Fin v) :
    ((G).ordinaryEdges-linkCharge D)*(2*anchorSum (fun z=>J.book.residual y z/C.stock))/
      ((v:Rat)*(v:Rat)) -
      ((6/C.stock)*((J.a*D₀:Nat):Rat) + fee + (v:Rat)/(gain:Rat) +
        (v:Rat)*(3*δ+(6*α/C.jointFloor)*e) + (G).degreeCost toll k y/(v:Rat)+η*(v:Rat))≤
      (count (complete.choices.flatMap AtomChoice.edges) (fun f=>backupTouches f y):Rat) := by
  have eq := settled_pinSeed_eq T t scale protect r run reach empty gfar home rad
    cost D₀ b α α1 rate cap thin st σ δ e ε μ win
  have laws (a : Fin D.jobs.length) : ((G).cell a).source=J.seat.law a :=
    congrFun (congrArg (fun S : BulkSeed R v 5 => S.law) eq) a
  have sparse : (G).Sparse := fun u=>Nat.le_trans (thin u) (Nat.le_add_right _ _)
  have H := (G).provisional_degree_bill rfl cost within y (fun i=>census i y) sparse J.same
    capture _ (paid y)
  have st0 : 0<C.stock := SColorTargets.stock_pos
  rw [T.stock] at st0 ⊢
  exact (G).degree_full_bill cost J.sound within y X rfl rfl J.book (fun x=>cap (.inl x)) J.regular
    st0 J.b0 J.b1 J.m1 (R.pinType X) (R.pin_type_owned X) laws gain amp gain0 bound size
    fee (3*δ+(6*α/C.jointFloor)*e) toll η k (source y) (color y) _ H

end BHPT.AtomPrep.AtomDecomposition.Expansion
