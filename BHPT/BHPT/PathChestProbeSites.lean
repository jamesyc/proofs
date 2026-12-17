module
public import BHPT.PathChestProbeClean

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine BHPT.AtomPrep Wire

variable {b j m n d : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {A : List (Fin j × Fin b)} {M : Fin j → List (Fin (hostOrder b))}
  {S : Fin n→AtomTemplate (hostOrder b) m}
  {owner : Fin j → Option (Fin m)} {V : List (Literal b j)}


noncomputable def panel (S : Fin n→AtomTemplate (hostOrder b) m)
    (L : SideLayout b) (owner : Fin j→Option (Fin m)) (G : Graph (hostOrder b))
    (A : List (Fin j × Fin b)) (M : Fin j → List (Fin (hostOrder b)))
    (V : List (Literal b j)) : BulkVacancy S :=
  scan S (V.map (tap L owner n))
    ((List.finRange b).filter (condition (V.map (beforeBit L G A M))))

theorem panel_bound (h : Required V) (big : 8≤d) :
    (panel S L owner G A M V).Bound d := by
  apply bound ((List.nodup_finRange _).filter _)
  · exact Nat.le_trans (List.length_filter_le _ _)
      (by rw [List.length_finRange]; unfold hostOrder; omega)
  · rw [List.length_map]
    exact Nat.le_trans h.limit big
  · omega
  · exact fun i _ => required_clean h i

/-- A successful assignment leaves each original prohibition intact,
and adds only its own billed slot tokens. -/
def kept (P : List (AtomChoice S)) (owner : Fin j→Option (Fin m))
    (M : Fin j → List (Fin (hostOrder b))) (u : Fin j) :=
  match owner u with
  | none => M u
  | some t => M u ++ ((P.flatMap AtomChoice.slots).filterMap fun p : Fin m × Fin (hostOrder b) =>
      if p.1=t then some p.2 else none)

theorem mem_kept (P : List (AtomChoice S)) {a : Fin j} {x : Fin (hostOrder b)}
    {t : Fin m} (yes : owner a=some t) :
    x∈kept P owner M a ↔ x∈M a ∨ (t,x)∈P.flatMap AtomChoice.slots := by
  unfold kept
  rw [yes]
  simp only [List.mem_append,List.mem_filterMap]
  apply or_congr_right
  constructor
  · rintro ⟨⟨u,y⟩,p,h⟩
    change (if u=t then some y else none)=some x at h
    split at h
    · cases Option.some.inj h;subst u;exact p
    · contradiction
  · intro k
    exact ⟨(t,x),k,by simp⟩

end BHPT.PathCase.StageG
