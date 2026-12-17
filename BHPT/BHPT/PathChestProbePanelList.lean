module
public import BHPT.PathChestProbeContinuity

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine BHPT.AtomPrep Wire

variable {b j m n d : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {A : List (Fin j × Fin b)} {M : Fin j → List (Fin (hostOrder b))}
  {S : Fin n→AtomTemplate (hostOrder b) m}
  {owner : Fin j → Option (Fin m)} {V : List (Literal b j)}


noncomputable def admissiblePanels (b j : Nat) : List (List (Literal b j)) := by
  classical
  exact (ShortWords.words (Literal.alphabet b j) 8).filter fun w => decide (Required w)

theorem admissible_mem : V∈admissiblePanels b j ↔ Required V := by
  classical
  unfold admissiblePanels
  rw [List.mem_filter,ShortWords.mem_words,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨⟨h.limit,fun u _ => Literal.in_alphabet u⟩,h⟩⟩

noncomputable def panels (S : Fin n→AtomTemplate (hostOrder b) m)
    (L : SideLayout b) (owner : Fin j→Option (Fin m)) (G : Graph (hostOrder b))
    (A : List (Fin j × Fin b)) (M : Fin j → List (Fin (hostOrder b))) :=
  (admissiblePanels b j).map (panel S L owner G A M)

theorem panels_size :
    (panels S L owner G A M).length ≤ (b*6+j*3+1)^8 := by
  rw [panels,List.length_map]
  unfold admissiblePanels
  exact Nat.le_trans (List.length_filter_le _ _) (by
    simpa only [Literal.length_alphabet] using ShortWords.cardinal (Literal.alphabet b j) 8)

theorem panels_bound (big : 8≤d) :
    ∀ W∈panels S L owner G A M,W.Bound d := by
  intro W u
  obtain ⟨V,p,rfl⟩ := List.mem_map.mp u
  exact panel_bound (admissible_mem.mp p) big

end BHPT.PathCase.StageG
