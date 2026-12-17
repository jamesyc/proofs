module
public import BHPT.PathChestProbeGateList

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


noncomputable def frequencyTests (S : Fin j→AtomTemplate v g)
    (J : FProgram v f t) (s : Fin v→Bool) (G : Graph v) :=
  (gates J s).flatMap fun good => (positions v).map (menu S G good)

theorem frequency_bound (S : Fin j→AtomTemplate v g) (J : FProgram v f t)
    (s : Fin v→Bool) (G : Graph v) (hd : 2≤d) :
    ∀ W∈frequencyTests S J s G,W.Bound d := by
  intro W m
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp m
  obtain ⟨A,r,rfl⟩ := List.mem_map.mp ha
  exact menu_bound G a ((position_mem A).mp r).1
    (Nat.le_trans ((position_mem A).mp r).2 hd) (by omega)

theorem frequency_size (S : Fin j→AtomTemplate v g) (J : FProgram v f t)
    (s : Fin v→Bool) (G : Graph v) :
    (frequencyTests S J s G).length ≤ (f*2+v*2)*(v+1)^2 := by
  rw [frequencyTests,ShortWords.flat_length _ _ (positions v).length
    (fun _ _ => List.length_map _),gates_length]
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (List.length_filter_le _ _) (by
    simpa only [List.length_finRange] using ShortWords.cardinal (List.finRange v) 2)

theorem FrequencyTarget.run {H l r : Nat} {A : List (Fin j × Fin b)}
    {s : Fin (hostOrder b)→Bool} {q : BulkSite (hostOrder b) m n→Rat}
    (f0 : FrequencyTarget J L G A s R q Δ H l r) (P : PaidOrdinaryAtoms R)
    (all : ∀ W∈frequencyTests R J s G,Read W P q Δ) :
    Frequency J L (GraphRemainder G (P.choices.flatMap AtomChoice.edges)) A s H l r := by
  apply f0.paid P
  · intro i c Y u a _
    exact all _ (List.mem_flatMap.mpr ⟨_,mem_program J s i c,
      List.mem_map.mpr ⟨Y,(position_mem _).mpr ⟨u,a⟩,rfl⟩⟩)
  · intro x c
    exact all _ (List.mem_flatMap.mpr ⟨_,mem_side J s x c,
      List.mem_map.mpr ⟨[x],(position_mem _).mpr (by simp),rfl⟩⟩)

end BHPT.PathCase.StageG
