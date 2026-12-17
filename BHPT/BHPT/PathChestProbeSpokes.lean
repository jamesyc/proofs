module
public import BHPT.PathChestProbeSurvival

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.Coins BHPT.AtomPrep BHPT.Binary BHPT.Nibble NativeSplit WeightedSplit

variable {v g j K c d : Nat} {S : Fin j → AtomTemplate v g}
  {T : List (AtomChoice S)} {w : Fin T.length → Rat}
  {D μ τ h e E ε : Rat} {ω : BulkSite v g j → Bool}

variable {ι : Type}

namespace Wire
variable {Y : List ι} {Z : List (Wire v g j ι)}

open BHPT.SmallCore


def line (g j : Nat) (x y : Fin v) : Option (BulkSite v g j) :=
  if h : x ≠ y then some (physicalToken j (Edge.ofDistinct x y h)) else none

theorem ends {x y : Fin v} {e : Edge v} (p : x ≠ y)
    (q : Edge.ofDistinct x y p=e) :
    (x=e.low ∧ y=e.high) ∨ (x=e.high ∧ y=e.low) := by
  subst e
  unfold Edge.ofDistinct
  split
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

theorem readLine {x y : Fin v} {t : BulkSite v g j}
    (k : line g j x y=some t) : ∃ p : x≠y,physicalToken j (Edge.ofDistinct x y p)=t := by
  unfold line at k
  split at k
  · exact ⟨by assumption,Option.some.inj k⟩
  · contradiction

theorem two_lines {x y z r : Fin v} {t : BulkSite v g j}
    (h : line g j x y=some t) (k : line g j z r=some t) :
    (x=z ∧ y=r) ∨ (x=r ∧ y=z) := by
  obtain ⟨p,w⟩ := readLine h
  obtain ⟨q,u⟩ := readLine k
  have eq := physical_token_inj (w.trans u.symm)
  have a := ends p eq
  have b := ends q rfl
  grind only

theorem reaches {x y : Fin v} {t : BulkSite v g j}
    (h : line g j x y=some t) : (BulkStar.physical x).admits t := by
  obtain ⟨p,eq⟩ := readLine h
  subst t
  refine ⟨_,decide_eq_true ?_,rfl⟩
  have a := ends p rfl
  grind only

def spoke (g j : Nat) (x : Fin v) (y : ι → Fin v)
    (inj : ∀ {i k},y i=y k → i=k) : Wire v g j ι where
  star := .physical x
  contact i := line g j x (y i)
  localStar _ _ := reaches
  unique i k _ h l := inj (by have := two_lines h l;grind only)

end Wire


end BHPT.PathCase.StageG
