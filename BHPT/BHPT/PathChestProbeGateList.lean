module
public import BHPT.PathChestProbeFrequency

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.Coins BHPT.AtomPrep BHPT.Binary BHPT.Nibble NativeSplit WeightedSplit

variable {v g j K c d : Nat} {S : Fin j → AtomTemplate v g}
  {T : List (AtomChoice S)} {w : Fin T.length → Rat}
  {D μ τ h e E ε : Rat} {ω : BulkSite v g j → Bool}

open Wire

variable {b f m t n : Nat} {J : FProgram (hostOrder b) f t}
  {L : SideLayout b} {G : Graph (hostOrder b)}
  {R : Fin n→AtomTemplate (hostOrder b) m} {Δ : Rat}


def gates (J : FProgram v f t) (s : Fin v→Bool) : List (Fin v→Bool) :=
  (List.finRange f).flatMap (fun i => [J.staticGate s i false 0,J.staticGate s i true 0]) ++
  (List.finRange v).flatMap (fun x => [sideGood s x false,sideGood s x true])

theorem gates_length (J : FProgram v f t) (s : Fin v→Bool) :
    (gates J s).length=f*2+v*2 := by
  rw [gates,List.length_append,
    ShortWords.flat_length _ _ 2 (fun _ _ => rfl),
    ShortWords.flat_length _ _ 2 (fun _ _ => rfl),
    List.length_finRange,List.length_finRange]

theorem mem_program (J : FProgram v f t) (s : Fin v→Bool) (i : Fin f) (p : Bool) :
    J.staticGate s i p 0∈gates J s := by
  apply List.mem_append.mpr
  exact .inl (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,by cases p <;> simp⟩)

theorem mem_side (J : FProgram v f t) (s : Fin v→Bool) (x : Fin v) (p : Bool) :
    sideGood s x p∈gates J s := by
  apply List.mem_append.mpr
  exact .inr (List.mem_flatMap.mpr ⟨x,List.mem_finRange _,by cases p <;> simp⟩)

def positions (v : Nat) :=
  (ShortWords.words (List.finRange v) 2).filter fun x => decide x.Nodup

theorem position_mem (A : List (Fin v)) :
    A∈positions v ↔ A.Nodup ∧ A.length≤2 := by
  rw [positions,List.mem_filter,ShortWords.mem_words,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.2,h.1.1⟩, fun h =>
    ⟨⟨h.2,fun _ _ => List.mem_finRange _⟩,h.1⟩⟩

end BHPT.PathCase.StageG
