module
public import BHPT.PathChestProbeWire

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.Coins BHPT.AtomPrep BHPT.Binary BHPT.Nibble NativeSplit WeightedSplit

variable {v g j K c d : Nat} {S : Fin j → AtomTemplate v g}
  {T : List (AtomChoice S)} {w : Fin T.length → Rat}
  {D μ τ h e E ε : Rat} {ω : BulkSite v g j → Bool}

variable {ι : Type}

namespace Wire
variable {Y : List ι} {Z : List (Wire v g j ι)}


theorem subcount (p q r : ι → Bool) (X : List ι)
    (s : ∀ i,p i=true → q i=true ∨ r i=true) :
    (X.filter p).length ≤ (X.filter q).length+(X.filter r).length := by
  induction X with
  | nil => simp
  | cons a L ih =>
    have h := s a
    cases b : p a <;> cases c : q a <;> cases d : r a <;>
      simp [b,c,d] at h ⊢ <;> omega

theorem exposure (nd : Y.Nodup) (x : BulkSite v g j) :
    (Y.filter (fun i => decide (x∈term Z i))).length ≤ Z.length := by
  induction Z with
  | nil => simp [term]
  | cons a L ih =>
    apply Nat.le_trans (subcount _
      (fun i => decide (a.contact i=some x))
      (fun i => decide (x∈term L i)) _ ?_)
    · have p := single Y nd a x
      rw [List.length_cons]
      omega
    · intro i h
      obtain ⟨r,m,hit⟩ := List.mem_filterMap.mp (of_decide_eq_true h)
      rcases List.mem_cons.mp m with q|q
      · subst r;exact .inl (decide_eq_true hit)
      · exact .inr (decide_eq_true (List.mem_filterMap.mpr ⟨r,q,hit⟩))

theorem bound (nd : Y.Nodup) (sy : Y.length ≤ v) (sz : Z.length ≤ d)
    (d0 : 1 ≤ d) (plain : ∀ i∈Y,(term Z i).Nodup) :
    (scan S Z Y).Bound d := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [scan,List.length_map]
    exact Nat.le_trans sy (Nat.le_mul_of_pos_left v d0)
  · simpa only [scan,List.length_map] using sz
  · intro t h
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp h
    exact ⟨Nat.le_trans (List.length_filterMap_le _ _) sz,plain i m⟩
  · intro x
    rw [scan,count,List.filter_map,List.length_map]
    exact Nat.le_trans (exposure nd x) sz
  · intro t h x p
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨a,m,q⟩ := List.mem_filterMap.mp p
    exact ⟨a.star,List.mem_map.mpr ⟨a,m,rfl⟩,a.localStar _ _ q⟩

end Wire

end BHPT.PathCase.StageG
