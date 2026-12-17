module
public import BHPT.PathChestLoadWitness

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.Coins BHPT.AtomPrep BHPT.Binary BHPT.Nibble NativeSplit WeightedSplit

variable {v g j K c d : Nat} {S : Fin j → AtomTemplate v g}
  {T : List (AtomChoice S)} {w : Fin T.length → Rat}
  {D μ τ h e E ε : Rat} {ω : BulkSite v g j → Bool}

variable {ι : Type}


/-- A probe contributes zero or one resource per tested index.
Distinct indices cannot address the same resource on this wire.
Different wires may still overlap; we bound total occurrences. -/
structure Wire (v g j : Nat) (ι : Type) where
  star : BulkStar v g
  contact : ι → Option (BulkSite v g j)
  unique : ∀ i k x,contact i=some x → contact k=some x → i=k
  localStar : ∀ i x,contact i=some x → star.admits x

namespace Wire

def term (Z : List (Wire v g j ι)) (i : ι) :=
  Z.filterMap fun a => a.contact i

def scan (S : Fin j → AtomTemplate v g) (Z : List (Wire v g j ι)) (Y : List ι) :
    BulkVacancy S :=
  ⟨Y.map (term Z),Z.map star⟩

theorem single (Y : List ι) (nd : Y.Nodup) (a : Wire v g j ι) (x : BulkSite v g j) :
    (Y.filter (fun i => decide (a.contact i=some x))).length ≤ 1 := by
  have aux (Z : List ι) (h : Z.Nodup) (p : ∀ i∈Z, a.contact i=some x) :
      Z.length ≤ 1 := by
    cases Z with
    | nil => simp
    | cons i L =>
      cases L with
      | nil => simp
      | cons k T =>
        have e := a.unique i k x (p i (by simp)) (p k (by simp))
        exact False.elim ((List.nodup_cons.mp h).1 (by simp [e]))
  exact aux _ (nd.filter _) (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)

end Wire

end BHPT.PathCase.StageG
