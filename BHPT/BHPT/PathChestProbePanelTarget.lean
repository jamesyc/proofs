module
public import BHPT.PathChestProbePanelList

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine BHPT.AtomPrep Wire

variable {b j m n d : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {A : List (Fin j × Fin b)} {M : Fin j → List (Fin (hostOrder b))}
  {S : Fin n→AtomTemplate (hostOrder b) m}
  {owner : Fin j → Option (Fin m)} {V : List (Literal b j)}


def tracks (L : SideLayout b) (G : Graph (hostOrder b)) (A : List (Fin j×Fin b))
    (M : Fin j → List (Fin (hostOrder b))) (f : Literal b j → Rat) (z : Rat) :=
  ∀ w,Required w → Near (beforeCount L G A M w) (predict f w) z

def PanelTarget (S : Fin n→AtomTemplate (hostOrder b) m)
    (L : SideLayout b) (owner : Fin j→Option (Fin m)) (G : Graph (hostOrder b))
    (A : List (Fin j × Fin b)) (M : Fin j → List (Fin (hostOrder b)))
    (q : BulkSite (hostOrder b) m n→Rat) (f : Literal b j → Rat) (z Δ : Rat) :=
  ∀ w,Required w →
    Near ((panel S L owner G A M w).score q) (predict f w) (z-Δ*(hostOrder b:Rat))

theorem box_near {x y z : Rat} (h : Nibble.Box (x-y) z) : Near x y z := by
  obtain ⟨a,b⟩ := h
  constructor <;> grind only

theorem PanelTarget.run {q : BulkSite (hostOrder b) m n→Rat}
    {f : Literal b j → Rat} {z Δ : Rat}
    (t : PanelTarget S L owner G A M q f z Δ)
    (P : PaidOrdinaryAtoms S) (read : ∀ W∈panels S L owner G A M,Read W P q Δ) :
    tracks L (GraphRemainder G (P.choices.flatMap AtomChoice.edges)) A
      (kept P.choices owner M) f z := by
  intro w m
  have h := read _ (List.mem_map.mpr ⟨w,admissible_mem.mpr m,rfl⟩)
  unfold Read at h
  rw [panel_result] at h
  exact ((box_near h).combine (t w m)).grow (by grind only)

end BHPT.PathCase.StageG
