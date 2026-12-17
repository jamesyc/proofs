module
public import BHPT.PathChestProbeProducts

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.Coins BHPT.AtomPrep BHPT.Binary BHPT.Nibble NativeSplit WeightedSplit

variable {v g j K c d : Nat} {S : Fin j → AtomTemplate v g}
  {T : List (AtomChoice S)} {w : Fin T.length → Rat}
  {D μ τ h e E ε : Rat} {ω : BulkSite v g j → Bool}

variable {ι : Type}

namespace Wire
variable {Y : List ι} {Z : List (Wire v g j ι)}


def available (P : List (AtomChoice S)) (x : BulkSite v g j) :=
  !(P.any fun t => decide (x∈t.2.footprint t.1))

theorem indicator_and (p q : Bool) : indicator (p && q) = indicator p*indicator q := by
  cases p <;> cases q <;> simp [indicator]

theorem event_product (P : List (AtomChoice S)) (U : List (BulkSite v g j)) :
    (U.map (BulkVacancy.flag P)).prod=indicator (U.all (available P)) := by
  induction U with
  | nil => rfl
  | cons a L ih => rw [List.map_cons,List.prod_cons,ih,List.all_cons,indicator_and];rfl

theorem actual_count (P : List (AtomChoice S)) (f : ι → Bool)
    (p : ∀ i∈Y, f i = ((term Z i).all (available P))) :
    (scan S Z Y).actual P = (Y.countP f:Rat) := by
  have h (i : ι) (m : i∈Y) :
      ((term Z i).map (BulkVacancy.flag P)).prod = indicator (f i) := by
    rw [event_product,p i m]
  unfold BulkVacancy.actual BulkVacancy.score scan
  simp only [List.map_map,Function.comp_def]
  rw [List.map_congr_left h]
  unfold indicator
  rw [←sum_filter_as_ite,rat_sum_const,Rat.mul_one,List.countP_eq_length_filter]

theorem actual_filter (P : List (AtomChoice S)) (s f : ι → Bool)
    (p : ∀ i∈Y, f i = (s i && (term Z i).all (available P))) :
    (scan S Z (Y.filter s)).actual P = (Y.countP f:Rat) := by
  have lit (i : ι) (m : i∈Y.filter s) : f i = ((term Z i).all (available P)) := by
    have e := List.mem_filter.mp m
    rw [p i e.1,e.2,Bool.true_and]
  rw [actual_count P f lit,List.countP_filter]
  apply congrArg Nat.cast
  apply List.countP_congr
  intro i m
  rw [p i m]
  cases s i <;> simp

end Wire

end BHPT.PathCase.StageG
