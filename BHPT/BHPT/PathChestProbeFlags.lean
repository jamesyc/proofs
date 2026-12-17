module
public import BHPT.PathChestProbeSpokes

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


def row (j : Nat) (p : Fin g) (y : ι → Fin v)
    (inj : ∀ {i k},y i=y k → i=k) : Wire v g j ι where
  star := .row p
  contact i := some (freeSlotToken j p (y i))
  localStar i _ h := ⟨y i,(Option.some.inj h).symm⟩
  unique _ _ _ h l := inj (free_slot_token_inj
    (Option.some.inj (h.trans l.symm))).2

def column (j : Nat) (y : Fin v) (p : ι → Fin g)
    (inj : ∀ {i k},p i=p k → i=k) : Wire v g j ι where
  star := .column y
  contact i := some (freeSlotToken j (p i) y)
  localStar i _ h := ⟨p i,(Option.some.inj h).symm⟩
  unique _ _ _ h l := inj (free_slot_token_inj
    (Option.some.inj (h.trans l.symm))).1

def skip (g j : Nat) (ι : Type) (x : Fin v) : Wire v g j ι where
  star := .physical x
  contact _ := none
  localStar _ _ h := by contradiction
  unique _ _ _ h _ := by contradiction

theorem flag_inj (x y : Bool) (e : indicator x=indicator y) : x=y := by
  cases x <;> cases y <;> simp [indicator] at *

theorem available_slot (P : List (AtomChoice S)) (a : Fin g) (x : Fin v) :
    available P (freeSlotToken j a x)=true ↔ (a,x)∉P.flatMap AtomChoice.slots := by
  have h : indicator (available P (freeSlotToken j a x))=
      indicator (!((P.flatMap AtomChoice.slots).contains (a,x))) :=
    BulkVacancy.flag_slot P a x
  simp [flag_inj _ _ h]

theorem no_line_slot {x y : Fin v} {a : Fin g} {r : Fin v} :
    line g j x y ≠ some (freeSlotToken j a r) := by
  intro h
  obtain ⟨_,e⟩ := readLine h
  exact physical_slot_distinct _ _ _ e

end Wire


end BHPT.PathCase.StageG
