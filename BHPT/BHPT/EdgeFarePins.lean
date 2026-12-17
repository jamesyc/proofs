module
public import BHPT.EdgeFibreDyadic
public import BHPT.TerminalPhysicalTagged

@[expose] public section

/-! Both oriented fares of an actual edge are read at once at the
original source labels.  The marks on the opposite slots remain
inside the prices. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open PinMerge FamilyAnchorState FrozenHubCopies PinSample Coins Nibble
variable {g K v base Q : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {w : ChargeRow F} {a τ : Rat} {b c : SourceFare F} (f : Edge v)

def Under (b : SourceFare F) (w : ChargeRow F) (a : Rat) : Prop :=
  ∀ i x,0≤b i x ∧ b i x≤a*(w i x:Rat)

def tipPair (b c : SourceFare F) : Coefficient F v :=
  fun i x t => (v:Rat)⁻¹*((if t=f.high then b i x else 0)+(if t=f.low then c i x else 0))

private theorem seen (v : Nat) {x : Rat} {r : Nat} (h : 0≤x ∧ x≤a*(r:Rat))
    (t y : Fin v) :
    0≤(if t=y then x else 0) ∧
    (if t=y then x else 0)≤a*((if t=y then r else 0:Nat):Rat) := by
  by_cases eq : t=y
  · simpa only [eq,ite_true] using h
  simp [eq,Rat.mul_zero]

theorem tip_pair_cover (v0 : 0<v) (bb : Under b w a) (cc : Under c w a)
    (i : Fin g) (x : Fin (F i).order) (t : Fin v) :
    0≤tipPair f b c i x t ∧ tipPair f b c i x t ≤
      a/(v:Rat)*(((if t=f.high then w i x else 0:Nat):Rat)+
                 ((if t=f.low then w i x else 0:Nat):Rat)) := by
  have hi := seen v (bb i x) t f.high
  have lo := seen v (cc i x) t f.low
  have vp := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  refine ⟨Rat.mul_nonneg vp (Rat.add_nonneg hi.1 lo.1),?_⟩
  have e := Rat.mul_le_mul_of_nonneg_left (rat_add_le hi.2 lo.2) vp
  rw [←Rat.mul_add] at e
  rw [tipPair,Rat.div_def,Rat.mul_comm a,Rat.mul_assoc _ a]
  exact e

theorem tip_pair_price (v0 : 0<v) (bb : Under b w a) (cc : Under c w a) (a0 : 0≤a) :
    Dominated (tipPair f b c) w (a/(v:Rat)) := by
  constructor
  intro i x t
  have e := tip_pair_cover f v0 bb cc i x t
  have z := ratio_nonneg a0 v0
  have p := Rat.mul_nonneg (Rat.natCast_nonneg (a:=w i x)) z
  refine ⟨Rat.le_trans (by grind) e.1,Rat.le_trans e.2 ?_⟩
  rw [Rat.mul_comm (w i x:Rat)]
  apply Rat.mul_le_mul_of_nonneg_left _ z
  have h := f.low_ne_high
  by_cases l : t=f.low
  · simpa only [l,ite_eq_right h,ite_true,Rat.natCast_ofNat,Rat.zero_add] using
      (Rat.le_refl (a:=(w i x:Rat)))
  rw [ite_eq_right l,Rat.natCast_ofNat,Rat.add_zero]
  split
  · exact Rat.le_refl
  exact Rat.natCast_nonneg

variable (X : U.Scaffold v) {Z : List (Fin v)} {r : Nat}
    (B : FrozenHubCopies X.hub (X.actualPinPool Z r))
    (low : B.DriftBasis (X.pinRow w) Q) (price : U.RowPrice w v v base (12*v))
    (a0 : 0≤a) (bb : Under b w a) (cc : Under c w a)
    (τ0 : 0<τ) (large : sparseCut 4 base Q τ a≤v)

noncomputable def tipAlarm : Alarm B.stock where
  signal L := decide (τ≤B.factual (X.pricedPins (tip_pair_price f price.unit_pos bb cc a0)
    (ratio_nonneg a0 price.unit_pos)) L-X.forecast B (tipPair f b c))
  cost := BulkPulse.fee v 4
  rare := by
    refine B.pair_upper_credited (w:=X.pinRow w) (y:=f.high) (z:=f.low)
      price.unit_pos low a0 ?_ ?_ ?_ τ0 large
    · have m := price.sum
      rw [X.sources_split price.off] at m
      change X.hubSum w≤_
      omega
    · intro h j t
      exact tip_pair_cover f price.unit_pos bb cc _ _ t
    · intro h j
      have old := List.mem_append_right (U (X.pinSite h j).1).skeleton (X.pin_site_original h j)
      exact price.peak _ _ (List.mem_append_left _ old)

theorem pin_paid_close {L : List (List B.Copy)} (paid : Joint B.stock L)
    (hit : (tipAlarm f X B low price a0 bb cc τ0 large).signal L=false) :
    X.paidScore (B.allocation paid) (tipPair f b c)-X.forecast B (tipPair f b c)<τ := by
  have bnd := Rat.not_le.mp (of_decide_eq_false hit)
  rw [X.price_paid B _ _ paid] at bnd
  exact bnd

end BHPT.AtomPrep.AtomDecomposition.Scaffold
