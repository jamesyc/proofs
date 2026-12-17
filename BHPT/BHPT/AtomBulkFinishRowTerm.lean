module
public import BHPT.AtomBulkFinishSpokeChain

@[expose] public section

/-! # The row price, independent of how the crop was selected

`Quoted` below is a pointwise one-letter estimate, not an inventory
or a drift hypothesis. It is supplied for every eligible short query
by the finite sampled screen. No realized width or assignment is used
to choose those queries.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

open FamilyAnchorState FamilyAnchorState.NativeAnchorRun
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : D.Sound}
variable {A Z : NativeAnchorState D v O E} {W : List (Fin g)} {tr : Trace v}

open AtomDecomposition
variable {C err : Rat} {L : Fin g→Nat} {exp : Nat} {price : Rat}

variable {B : BulkBoard R v c} {hk : (A.cur.A i).1<(D i).newOrder.length}


open BulkSnapshot
variable {r d j k l : Nat} {P : NativeAnchorPaint v g c}
    {s a η δ : Rat} {z : Fin v}

namespace BulkBoard
variable (B : BulkBoard R v c)

/-- A single conditional observation with its extra physical spoke
only on a last-position prescription. -/
def Quoted (P : NativeAnchorPaint v g c) (r : Nat) (i : Fin g)
    (Y : Trace v) (A : Fin v→Bool) (e : Rat) :=
  ∀ a,0<(B.job a).fixed→(B.cell a).source.first=P.base→
    ∀ X : B.Entry a,(X.position+1=(B.job a).free→FixedQueryGood B.geometry r i (Y++[X.pivot]))→
    Box (anchorObserve (((aux P).tags B.status B.tape).raw i Y) A X.source-X.target) e

theorem quote {J : List (BulkWriter v B.p)} {H : BulkSnapshot B.paint P B.ink.ordinaryEdge s C a}
    (screen : H.Screens B.geometry r z J K B.amp δ B.status B.tape)
    (listed : ∀ t,(⟨(B.cell t).source,(B.cell t).trials⟩ : BulkWriter v B.p)∈J)
    (active : ∀ x y,y∉B.gate.banned (.inl x)→P.queryEdge x y=true)
    (slot : anchorReject (P.staticSlot i)≤j) (edge : ∀ x,anchorReject (P.queryEdge x)≤k)
    (cap : ∀ x,(B.gate.banned (.inl x)).length≤l)
    {Y : Trace v} {A : Fin v→Bool} (two : Y.length≤2)
    (old : FixedQueryGood B.geometry r i Y)
    (level : Level (P:=P) (C:=C) i Y A B.status B.tape η)
    (guard : anchorReject A≤d)
    (mass : ∀ y,0≤anchorMeasure (((aux P).tags B.status B.tape).raw i Y) A y ∧
      anchorMeasure (((aux P).tags B.status B.tape).raw i Y) A y≤p) :
    B.Quoted P r i Y A (frame v C (B.amp^3) η δ d (j+3*k) l p) := by
  intro t fixed role X extra
  exact screen.target level X (listed t) (R.free_le B.label B.slots B.edges t) fixed
    B.rate role active two old extra guard slot edge cap mass

/-- All placements in a normalized row carry its source law. The
predicate here does not require such a law on pins, skeleton
primaries, or jobs without an attachment. -/
def NewBase (P : NativeAnchorPaint v g c) (i : Fin g) : Prop :=
  ∀ t∈D.atGuest i,∀ x∈R.roster i .primary [] t,x∈(D i).newOrder→
    (B.cell t).source.first=P.base

end BulkBoard

namespace BulkReport
variable (T : BulkReport B i)

theorem at_current (early : B.Earlier) (rad : 2*r≤B.reach) (pay : T.factor≠0)
    (base : B.NewBase P i) (cost : D.Costed w N limit) (dom : D.Recrop U)
    (M : NativeAnchorRun good p A W) (hit : M.Reaches Z tr) (names : B.label=Z.cur.label)
    (row : A.cur.AnchorRow i hk p)
    (same : row.tags=(aux P).tags B.status B.tape)
    (old : FixedQueryGood B.geometry r i ((A.cur.A i).2.directLabels hk))
    (e0 : 0≤err)
    (priced : B.Quoted P r i ((A.cur.A i).2.directLabels hk)
      (A.cur.S.allowed i ((A.cur.A i).2.predecessorGuard hk)
       ((A.cur.A i).2.earlierLabels hk) ((A.cur.A i).2.directLabels hk)) err) :
    Box (rowMean row (T.pulse.entry A i))
      ((U.fixedTest i [] ((D i).current (A.cur.A i).1 hk):Rat)*err) := by
  let y := (D i).current (A.cur.A i).1 hk
  rw [T.at_row row early M hit names (B.label i y)]
  apply dom.sitePost_box cost R B.label B.slots B.edges i .primary [] _ err e0
  apply T.price_now row y e0
  intro t m hz x hw live
  have fresh : y∈(D i).newOrder := List.getElem_mem hk
  rw [row_mean_is_native_observation,same]
  exact priced t live.2.1 (base t m _ hz fresh) (T.item t x)
    (fun _ => T.extended rad pay early M hit names m hz old x hw live)

end BulkReport
end BHPT.AtomPrep.PinMerge
