module
public import BHPT.PhysicalPrimaryPins

@[expose] public section

/-! Whole lower ledger for the original primary jobs.  New sources,
old pins and the signed correction arising from direct predecessors
are charged at the same host, without turning the latter into a
separate signwise hypothesis. -/
namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion SmallMenu
variable {v g K w l n : Nat} {F : Family g}
    (S : Stage F K w l v) (crop : S.Crops) (X : S.uncut.Scaffold v)
    {R : (S.result crop).Expansion} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    {L : Fin g→Nat} (cost : (S.result crop).Costed w v L)
    (w0 : 0<w) (fit : ∀ i,(F i).order≤v) (few : g≤2*v)
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    (A : NativeAnchorState (S.result crop) v O E)
    (G : BulkBoard R v 5) (seat : G.before=J.seat)

local notation "κ₀" => (TipBook.Tape.chartRate C.jointFloor)
local notation "paint" => (T.actualAnchor t scale protect)
local notation "paper" => (T.nativeSnapshot t scale protect)
local notation "bank" => (T.colors.bulkPaint t scale protect)
local notation "nSites" => ((X.bound.fixedDegree+1)^X.bound.radius+X.columnCap)
local notation "V" => (v:Rat)

def sourceFee (v g w b sites : Nat) (M chart δ e hub direct fresh : Rat) : Rat :=
  (Scaffold.sourceDebt v g w b M + primaryPaintFee v sites chart δ e + hub +
    ((v:Rat)^2*direct) + fresh)/(v:Rat)

set_option maxHeartbeats 1000000 in
include w0 few seat in
theorem source_join {δ e : Rat} (e0 : 0≤e)
    {d : Nat} {k : BulkKeep v g} {ω : PlanAddress (bulkPlanSize bank k)→Bool}
    {σ : BulkTape v g 5} (y : Fin v)
    (read : (R.primarySlotColumn paint y paper cost (S.sound crop) fit).Read bank d k ω σ δ e)
    {hub direct fresh : Rat}
    (pin : X.primaryHubGoal R J.book.pin.O y ≤
      V*(A.cur.measuredWeight R.primaryWeight [y]:Rat)+hub)
    (old : -(V^2*direct)≤oldDirect A ((aux paint).tags (BulkGauge.state bank d k ω) σ)
      y (asFare R.primaryWeight))
    (active : V*(A.cur.measuredWeight R.primaryWeight [y]:Rat)+
      banked A ((aux paint).tags (BulkGauge.state bank d k ω) σ) y (asFare R.primaryWeight) ≤
        V*G.primaryCount y+fresh) :
    G.sourcePlan (fun _=>1) y/V -
      sourceFee v g w J.book.badGuests.length nSites J.M κ₀ δ e hub direct fresh ≤
      G.primaryCount y := by
  have cov := X.source_ideal_upper R y cost J (fun _=>rfl) (fun _=>rfl) w0 G seat
  have light := R.primary_raw_lower paint y paper cost (S.sound crop) fit few e0 read
    (R.primary_dark_cost y T t scale protect)
  have eq : (paint).base=(J.law none).first := rfl
  rw [eq] at light
  unfold banked at active
  have p := Rat.natCast_pos.mpr J.v0
  apply Rat.le_of_mul_le_mul_right _ p
  rw [sourceFee,show ∀ a b c:Rat, (a-b)*c=a*c-b*c by intros;grind only,
    Rat.div_mul_cancel (Rat.ne_of_gt p),Rat.div_mul_cancel (Rat.ne_of_gt p)]
  grind only

end BHPT.AtomPrep.Decomp.Stage
