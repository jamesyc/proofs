module
public import BHPT.PathProgramLeading
public import BHPT.PathCaseAP1Loss
public import BHPT.PathCaseAVolumeDebit
public import BHPT.PathCaseAWholeGeometry

@[expose] public section

/-! The complete unpainted P1 row uses the exact crop inventory and
the single post-tilt seat law. The parity and extra-prior debit
includes all original edge occurrences, not a favorable subset. -/
namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin PTilt
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π : Rat}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c) (stock : hostBudget n≤162*c*bareStock F P)
    (cut : pathFillCutoff w K c≤hostOrder n)
    (fine : pathTiltSeed c≤h) (l0 : 1≤l)
local notation "N" => (hostOrder n)
local notation "D₀" => (2*hubQuota w K N)
local notation "Vol" => (A.volume s stock)
local notation "In" => (A.input c0 cut s stock)
local notation "Seat" => (A.working c0 cut s stock fine)
local notation "Crop" => (A.S.trim A.C A.high A.ok)
local notation "Cut" => (A.S.costed A.C A.high A.ok l0)
local notation "Clean" => (A.S.expand_clean A.C A.high A.ok)
local notation "Λ" => (primaryMax c+primaryMin c/2)

theorem normalized_stock :
    (In).normal+(In).pathMass+(In).endMass=(rosterLoadProfile A.X.hub n (Nat.succ_pos _)).stock :=
  ((Vol).mass_eq (A.normal c0) (A.parents c0 cut)).trans (A.actual_stock s stock)

include l0 in
theorem path_order_price (w0 : 0<w) {a : Rat} (a0 : 0<a)
    (lbig : natCeil (256*Λ/a)≤l)
    (large : Program.p1GeometryCutoff w K (2*prepCoeff w K) 10 (primaryMin c) (primaryMax c) a≤N)
    (B : BulkBoard A.R (hostOrder n) 5)
    (I : A.S.D.Installed (hostOrder n))
    (law : ∀ j,(B.cell j).source=(Seat).law j) (y : Fin N) :
    offDegree (p1Joint (A.J.law none) In) y-a*(N:Rat)/16≤
      (B.pathOrdinaryNominal (A.S.pathChanges A.C A.high A.ok Clean B) y+B.sourcePlan (fun _=>1) y)/(N:Rat) := by
  let q := A.tiltBook c0 cut s stock fine
  obtain ⟨b0,b1,m1⟩ := (primary_floor_ranges c0).2.2.2.2
  have b02 : 0<primaryMin c/2 := Rat.mul_pos b0 (Rat.inv_pos.mpr (by decide))
  have b12 : primaryMin c/2≤1 := by simp only [Rat.div_def];grind only
  have M1 : 1≤Λ := by grind only
  have v0 := (show 0<N from Nat.succ_pos _)
  have mass := A.actual_stock s stock
  have h := A.stock_lower s stock c0
  rw [mass] at h
  have pos : 0<(rosterLoadProfile A.X.hub n v0).stock := by grind only
  have exc := Nat.mul_le_mul A.frame.guard.rare (Nat.le_trans (Nat.le_succ _) A.frame.guard.degree)
  rw [←Nat.pow_add,prepLevel,←Nat.add_mul,←Nat.two_mul] at exc
  have stockEq : (Vol).unpinned=hostBudget n-A.S.D.pinMass :=
    Nat.eq_sub_of_add_eq ((A.X.pin_roster_exact) ▸ A.volume_debit s stock)
  have cnt := A.S.actual_volume_debit A.C A.high A.ok B I s Vol stockEq A.S.D.nonPinPriorPrice
    (A.S.D.prior_less_pins_le A.S.sound)
  let src := A.R.pinType A.X
  have guards (j) : src j=none ∨ ∃ h∈A.X.hub,src j=some h.site ∧ h.guest=(B.job j).guest :=
    A.R.pin_type_owned A.X j
  have eq := A.S.fixed_parent_laws A.C A.high A.ok (A.original c0 cut) B A.J v0 b0 b1 m1 src
  have go (parents : ParentLaws A.C N) (Q : PathJointBook A.J ((Vol).input (A.normal c0) parents))
      (same : parents=A.S.preTiltParents A.C A.high A.ok B A.J v0 b0 b1 m1 src)
      (cell : ∀ j,(B.cell j).source=Q.cutLaw v0 b02 b12 M1 (src j)) :
      offDegree (p1Joint (A.J.law none) ((Vol).input (A.normal c0) parents)) y-a*(N:Rat)/16≤
        (B.pathOrdinaryNominal (A.S.pathChanges A.C A.high A.ok Clean B) y+B.sourcePlan (fun _=>1) y)/(N:Rat) := by
    let J := A.S.preTiltParents A.C A.high A.ok B A.J v0 b0 b1 m1 src
    let Q' : PathJointBook A.J ((Vol).input (A.normal c0) J) :=
      Eq.mp (congrArg (fun pp=>PathJointBook A.J ((Vol).input (A.normal c0) pp)) same) Q
    have cell' : ∀ j,(B.cell j).source=Q'.cutLaw v0 b02 b12 M1 (src j) := by
      cases same
      exact cell
    have geo := A.S.full_path_unpainted_debit («D₀»:=D₀) A.C A.high A.ok B Clean A.J Vol s.positive b0 b1 m1 b02 b12 M1 src
      guards A.regular pos A.active_clear (fun x=>A.incidence (.inl x)) _ Cut
      (A.deck.batch.orders s) ((A.deck.batch.ids.length+A.S.D.nonPinPriorPrice:Nat):Rat) cnt y mass Q' cell'
    have z := A.S.whole_geometry_fee A.J _ Q' y M1 Cut w0 (fun i=>(A.S.priced i).ordinary) s.upper D₀
      (2*prepCoeff w K) 10 a a0 lbig exc large
    rw [same]
    simp only [Rat.sub_eq_add_neg] at geo ⊢
    exact Rat.le_trans (rat_add_le Rat.le_refl (Rat.neg_le_neg z)) geo
  exact go _ q eq law
end BHPT.AtomPrep.Parity.PathOpening
