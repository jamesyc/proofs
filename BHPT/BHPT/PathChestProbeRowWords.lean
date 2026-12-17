module
public import BHPT.PathChestProbeRowCheck

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine BHPT.AtomPrep Wire

variable {b j m n d : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {A : List (Fin j × Fin b)} {M : Fin j → List (Fin (hostOrder b))}
  {S : Fin n→AtomTemplate (hostOrder b) m}
  {owner : Fin j → Option (Fin m)} {V : List (Literal b j)}

variable {q : Nat} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
  {D : DBook I L G j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {δ : Role→Rat} {z Δ : Rat}


def symbols (b : Nat) : List (Site b) :=
  (List.finRange b).flatMap fun x => [(.x,x),(.y,x),(.z,x)]

theorem symbol_in (u : Site b) : u∈symbols b := by
  obtain ⟨s,x⟩ := u
  exact List.mem_flatMap.mpr ⟨x,List.mem_finRange _,by cases s <;> simp⟩

def rowLists (b : Nat) :=
  (ShortWords.words (symbols b) 4).filter (fun w => decide (w.map Prod.snd).Nodup)

theorem rowList_iff {W : List (Site b)} : W∈rowLists b ↔ SignedWord W := by
  rw [rowLists,List.mem_filter,ShortWords.mem_words,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,
    fun h => ⟨⟨h.1,fun u _ => symbol_in u⟩,h.2⟩⟩

def rowTests (D : DBook I L G j q) := (rowLists b).map (rowPanel D)

theorem row_size (D : DBook I L G j q) :
    (rowTests D).length ≤ (b*3+1)^4 := by
  rw [rowTests,List.length_map]
  have eq : (symbols b).length=b*3 := by
    rw [symbols,ShortWords.flat_length _ _ 3 (fun _ _ => rfl),List.length_finRange]
  exact Nat.le_trans (List.length_filter_le _ _)
    (by rw [←eq]; exact ShortWords.cardinal _ _)

theorem row_restricted (D : DBook I L G j q) (j0 : j ≤ hostOrder b)
    (dp : 4≤d) : ∀ W∈rowTests D,W.Bound d := by
  intro W m
  obtain ⟨U,h,rfl⟩ := List.mem_map.mp m
  exact row_bound D j0 (rowList_iff.mp h) dp

end BHPT.PathCase.StageG
