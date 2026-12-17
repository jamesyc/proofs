module
public import BHPT.AtomBulkFinishProfiles
public import BHPT.AtomBulkFinishShoreAvg

@[expose] public section

/-! # Reading a precommitted role from the sampled catalogue
These data contain only literal bank, prepaint and observed
raw-score inputs.  Neither a placed anchor array nor an
ordinary demand bound occurs in this snapshot.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary PinColor BulkPattern
variable {v g c K r : Nat} {P : NativeAnchorPaint v g c} {B : BulkPaint v g c}
    {s p α a C η δ : Rat} {t : Fin c} {Q : Name v g→Name v g→Prop}
    {st : BulkStatus v g} {σ : BulkTape v g c} {J : List (BulkWriter v p)}



namespace BulkSpokes
variable {β : Rat} (S : BulkSpokes P t C a)
    (Q : Name v g→Name v g→Prop) (r : Nat) (z : Fin v)
    (L : List (Fin v→Rat)) (b0 : 0≤β) (all : ∀ f∈L,∀ u,Box (f u) β)

def SeenPair (B : NativeBank v g) (n : Nat) (s q : Rat)
    (P : NativeAnchorPaint v g c) (st : BulkStatus v g) (σ : BulkTape v g c)
    (δ : Rat) (J : AtomTupleForecast v g c) : Prop :=
  Box (scoreOf (J.colorRows P.stock st) σ-
    J.predictedTaggedMass B n P.stock (allNativePorts v g) (shoreKeep s q)) δ

theorem budget_pair {B : NativeBank v g} {n : Nat} {s q δ e : Rat}
    {st : BulkStatus v g} {σ : BulkTape v g c} (e0 : 0≤e)
    (paid : ∀ J∈S.menu Q r z L b0 all,
      SeenPair B n s q P st σ (3*δ+((v^J.free:Nat):Rat)*(J.range*((J.tags.length:Rat)*e))) J) :
    ∀ J∈S.menu Q r z L b0 all,SeenPair B n s q P st σ (3*δ+C^5*(β*C)*(4*e)) J := by
  intro J mem
  have a := S.offered Q r z L b0 all mem
  have k : (J.tags.length:Rat)≤4 := Rat.natCast_le_natCast.mpr a.2.2.1
  have non := Rat.mul_nonneg (Rat.pow_nonneg (n:=5) S.C0) (Rat.mul_nonneg b0 S.C0)
  apply (paid J mem).weaken
  rw [←Rat.mul_assoc,S.exact_charge Q r z L b0 all mem]
  exact rat_add_le Rat.le_refl (Rat.mul_le_mul_of_nonneg_left
    (Rat.mul_le_mul_of_nonneg_right k e0) non)

end BulkSpokes

structure BulkSnapshot (B : BulkPaint v g c) (A : NativeAnchorPaint v g c)
    (t : Fin c) (s C a : Rat) where
  rate : BulkSpokes A t C a
  stocks : B.stock=A.stock
  slotKeep : Rat
  keep : B.keepRate=shoreKeep s slotKeep
  prepared : ∀ u,(A.stock u).idealVacant=nativeDyadicVacancyShore B.bank B.rounds s slotKeep u
  prot : ∀ u,(A.stock u).protMass=1-shoreKeep s slotKeep u
  base : ∀ u,0≤A.base u

namespace BulkSnapshot
variable (H : BulkSnapshot B P t s C a)

/-- No change to the original one-rate stock in S. -/
def uniform (rate : BulkSpokes P t C a) (stocks : B.stock=P.stock)
    (keep : B.keepRate=fun _ => s)
    (prepared : ∀ u,(P.stock u).idealVacant=nativeDyadicVacancy B.bank B.rounds s u)
    (prot : ∀ u,(P.stock u).protMass=1-s)
    (base : ∀ u,0≤P.base u) : BulkSnapshot B P t s C a where
  rate := rate
  stocks := stocks
  slotKeep := s
  keep := shore_uniform keep
  prepared u := by
    have k : (shoreKeep s s : NativePort v g→Rat)=(fun _ => s) := by
      funext p; cases p <;> rfl
    rw [nativeDyadicVacancyShore,k]
    exact prepared u
  prot u := by
    rw [prot]
    cases u <;> rfl
  base := base

abbrev aux (P : NativeAnchorPaint v g c) := P.withInverseDensities

private theorem pass {x y z : Rat} (a : x<y) (b : y≤z) : x<z := by grind

include H
theorem density (z : NativePort v g) (k : Fin c) :
    B.density (z,k)=(P.stock z).wanted k := by
  unfold BulkPaint.density
  rw [H.keep,H.stocks]
  exact prepared_color_raw_mean_shore B.bank B.rounds s H.slotKeep z (P.stock z) (H.prot z) (H.prepared z) k

theorem bounded (st : BulkStatus v g) (σ : BulkTape v g c) :
    ((aux P).tags st σ).Bounded C :=
  P.inverse_tag_room st σ a C H.rate.positive H.rate.one H.rate.cap
    (fun y => ⟨H.base y,(H.rate.base y).2⟩) H.rate.slot H.rate.direct

theorem paid (i : Fin g) (x y : Fin v) (active : P.queryEdge x y=true) :
    edgeFactor B st σ t x y=(aux P).probe t st σ i x y := by
  by_cases d : x≠y
  · have q : (aux P).queryEdge x y=true := active
    rw [edgeFactor_of_ne _ _ _ _ _ _ d,rawFactor,H.density,BulkSlice.BulkPaintRead,
      H.stocks,NativeAnchorPaint.probe,ite_eq_left q,
      NativeAnchorPaint.probeScale,dite_eq_left d,anchorDirectPort,dite_eq_left d,
      Rat.div_def,Rat.mul_comm]
    rfl
  simp only [NativeAnchorPaint.queryEdge,dite_eq_right d,Bool.false_eq_true] at active

theorem probe_cap (i : Fin g) (x y : Fin v) :
    Box ((aux P).probe t st σ i x y) C := by
  have c0 := H.rate.C0
  unfold NativeAnchorPaint.probe
  split
  · rename_i active
    have bound := H.rate.extraBox x y active
    have raw := finite_color_term_unit (aux P).stock st (anchorDirectPort i x y,t) σ
    have inunit : Box ((colorTapeTag (aux P).stock st (anchorDirectPort i x y,t)).eval σ) 1 :=
      ⟨Rat.le_trans (by decide) raw.1,raw.2⟩
    simpa only [Rat.mul_one] using bound.mul inunit
  exact ⟨by grind,c0⟩

theorem fresh_pos {i : Fin g} {W : Fin v→Bool} {L : Trace v} {y}
    (m : P.queryLegal W i L y=true) :
    0<(P.stock (guestSlotPort i y)).wanted P.slotColor :=
  pass H.rate.positive (H.rate.slot _ _ (NativeAnchorPaint.query_legal_parts m).2.1)

theorem direct_pos {i : Fin g} {W : Fin v→Bool} {L : Trace v} {y}
    (m : P.queryLegal W i L y=true) {x} (h : x∈L) (d : x≠y) :
    0<(P.stock (physicalPort (Edge.ofDistinct x y d))).wanted P.directColor := by
  obtain ⟨_,ok⟩ := (NativeAnchorPaint.query_legal_parts m).2.2 x h
  have dir := H.rate.direct _ ok
  have a0 := H.rate.positive
  exact pass a0 dir

theorem normal_pos {i : Fin g} {W : Fin v→Bool} {L : Trace v} {y}
    (m : P.queryLegal W i L y=true) {x} (h : x∈L) (d : x≠y) :
    0<(P.stock (physicalPort (Edge.ofDistinct x y d))).wanted t := by
  obtain ⟨_,ok⟩ := (NativeAnchorPaint.query_legal_parts m).2.2 x h
  exact pass H.rate.positive (H.rate.extra _ ok)

end BulkSnapshot
end BHPT.AtomPrep.PinMerge
