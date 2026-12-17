module
public import BHPT.PathChestProbeLimits

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.Coins BHPT.AtomPrep BHPT.Binary BHPT.Nibble NativeSplit WeightedSplit

variable {v g j K c d : Nat} {S : Fin j → AtomTemplate v g}
  {T : List (AtomChoice S)} {w : Fin T.length → Rat}
  {D μ τ h e E ε : Rat} {ω : BulkSite v g j → Bool}

variable {ι : Type}

namespace Wire
variable {Y : List ι} {Z : List (Wire v g j ι)}


def value (q : BulkSite v g j → Rat) (i : ι) (a : Wire v g j ι) : Rat :=
  match a.contact i with
  | none => 1
  | some x => q x

theorem readFactors (q : BulkSite v g j → Rat) (i : ι) :
    ((term Z i).map q).prod = (Z.map (value q i)).prod := by
  induction Z with
  | nil => rfl
  | cons a L ih =>
    unfold term at ih ⊢
    cases m : a.contact i <;>
      simp [m,ih,value]

theorem product_price (S : Fin j → AtomTemplate v g)
    (q : BulkSite v g j → Rat) (f : Wire v g j ι → Rat)
    (constant : ∀ i∈Y,∀ w∈Z,value q i w = f w) :
    (scan S Z Y).score q = (Y.length:Rat)*(Z.map f).prod := by
  have p (i : ι) (m : i∈Y) :
      ((term Z i).map q).prod = (Z.map f).prod := by
    rw [readFactors,List.map_congr_left (constant i m)]
  unfold BulkVacancy.score scan
  simp only [List.map_map,Function.comp_def]
  rw [List.map_congr_left p,rat_sum_const]

theorem equal_price (S : Fin j → AtomTemplate v g)
    (q : BulkSite v g j → Rat) (c : Rat)
    (constant : ∀ i∈Y,((term Z i).map q).prod = c) :
    (scan S Z Y).score q = (Y.length:Rat)*c := by
  unfold BulkVacancy.score scan
  simp only [List.map_map,Function.comp_def]
  rw [List.map_congr_left constant,rat_sum_const]

end Wire

end BHPT.PathCase.StageG
