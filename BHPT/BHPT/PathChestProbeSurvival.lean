module
public import BHPT.PathChestProbeSampler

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


def alive (P : List (AtomChoice S)) (i : ι) (a : Wire v g j ι) :=
  match a.contact i with
  | none => true
  | some x => available P x

theorem readAlive (P : List (AtomChoice S)) (i : ι) :
    (term Z i).all (available P) = Z.all (alive P i) := by
  induction Z with
  | nil => rfl
  | cons a L ih =>
    unfold term at ih ⊢
    cases m : a.contact i <;> simp [m,ih,alive]

theorem from_terms {κ : Type} (f : κ → Wire v g j ι)
    (B : List κ) (i : ι)
    (h : B.Pairwise fun a b => ∀ x,
      (f a).contact i=some x → (f b).contact i≠some x) :
    (term (B.map f) i).Nodup := by
  unfold term
  induction B with
  | nil => exact List.nodup_nil
  | cons a L ih =>
    have q := List.pairwise_cons.mp h
    have k := ih q.2
    cases m : (f a).contact i with
    | none => simpa [m] using k
    | some x =>
      rw [List.map_cons,List.filterMap_cons,m]
      apply List.nodup_cons.mpr
      refine ⟨?_,k⟩
      intro e
      obtain ⟨b,u,l⟩ := List.mem_filterMap.mp e
      obtain ⟨z,e',rfl⟩ := List.mem_map.mp u
      exact q.1 z e' x m l

theorem true_edge (P : List (AtomChoice S)) (e : Edge v) :
    available P (physicalToken j e)=true ↔ e∉P.flatMap AtomChoice.edges := by
  simp [available,AtomRealization.exact_physical,
    List.mem_flatMap,AtomChoice.edges]

end Wire


end BHPT.PathCase.StageG
