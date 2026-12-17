module
public import BHPT.PathChestCutMeans

@[expose] public section

/-! Block retention converts measured D degrees directly to the exact
owed E mean. This also handles a zero denominator: a genuine menu
then forces the owed count to be zero. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine EFlip RoleFrame Wire

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)

variable {L : SideLayout b} {j : Nat}
  {A : List (Fin j×Fin b)} {V : Fin j→List (Fin (hostOrder b))}
  {side : Bool→Rat} {cross : Rat} {δ : Role→Rat} {z : Rat}
  (live : Live L G) (sl : ∀ i,E.side (L.left.toFun i)=false)
  (sr : ∀ i,E.side (L.right.toFun i)=true)
  (tr : tracks L G A V (StageG.rate side cross δ) z)
variable {Δ : Rat} (M : MenuPlan E.roster.templates 8 17 Δ)
  (legal : ∀ a∈M.T,E.roster.positionLegal a)

include M legal in
theorem exact_fraction (k : Option Bool) :
    bankFraction E k*((bankEdges E k).length:Rat)=(bankOwed E k:Rat) := by
  by_cases p : 0<(bankEdges E k).length
  · exact ratio_value p
  have empty := List.eq_nil_of_length_eq_zero (show (bankEdges E k).length=0 by omega)
  have e := bank_sum E M legal k
  rw [empty,List.map_nil,List.sum_nil] at e
  rw [empty,List.length_nil,Rat.natCast_ofNat,Rat.mul_zero]
  exact e

def retainedMean (a k : Bool) : Rat :=
  degreeMultiplier k*(bankOwed E (degreeKey a k):Rat)*(b:Rat)⁻¹

include live sl sr tr M legal in
theorem named_retained (a k : Bool) (i : Fin b) (z0 : 0≤z) (hb : 0<b) :
    Near ((amount E.side (FStock.named L a i) k G:Rat) * signedFraction E (FStock.named L a i) k)
      (retainedMean E a k) (z+z) := by
  have p := (tracks.degree_band live sl sr tr a k i).combine
    (tracked_mean E live sl sr tr a k z0 hb)
  let r := bankFraction E (degreeKey a k)
  obtain ⟨r0,r1⟩ := bankFraction_range E M legal (degreeKey a k)
  have q := (p.scale r0).grow (show r*(z+z) ≤ z+z by
    have := Rat.mul_le_mul_of_nonneg_right r1 (show 0≤z+z by grind only)
    rwa [Rat.one_mul] at this)
  have center : r*(degreeMultiplier k*((bankEdges E (degreeKey a k)).length:Rat)*(b:Rat)⁻¹)=
      retainedMean E a k := by
    have val := exact_fraction E M legal (degreeKey a k)
    unfold retainedMean r
    rw [←Rat.mul_assoc,←Rat.mul_assoc,Rat.mul_comm _ (degreeMultiplier k),Rat.mul_assoc _ _ ((bankEdges E (degreeKey a k)).length:Rat),val]
  unfold r at center
  rw [center] at q
  rw [Rat.mul_comm,signedFraction,named_colour sl sr]
  exact q

include live sl sr tr M legal in
theorem e_quote_named (a k : Bool) (i : Fin b) (z0 : 0≤z) (hb : 0<b)
    {η : Rat} (η0 : 0≤η)
    (point : ∀ x k y,G.Adj y x → sideGood E.side x k y=true → ∀ ne : x≠y,
      Near (remain M.T M.w (physicalToken t (Edge.ofDistinct x y ne)))
        (signedFraction E x k) η) :
    Near (sideQuote E.roster.templates E.side G (FStock.named L a i) (remain M.T M.w) k)
      (retainedMean E a k) ((hostOrder b:Rat)*η+(z+z)) := by
  have p := side_quote_near E.roster.templates E.side G (FStock.named L a i)
    (remain M.T M.w) k _ _ (point _ k)
  have u : amount E.side (FStock.named L a i) k G≤hostOrder b :=
    Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange]; exact Nat.le_refl _)
  have v := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr u) η0
  exact (p.grow v).combine (named_retained E live sl sr tr M legal a k i z0 hb)

end BHPT.PathCase.StageG
