module
public import BHPT.PathChestProbeDForecast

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


/-- Keep upstream pressure observers in the same realization, e.g.
those for future J2 menus whose slot predicates are frozen at D. -/
theorem pay_gridD_with {k : Nat} {f : Literal b j→Rat} {z₀ : Rat}
    (plan : MenuPlan D.roster.templates d (k+1) Δ)
    (p : DForecast D (remain plan.T plan.w) f δ z₀ z Δ)
    (s : 16≤hostOrder b) (j0 : j≤hostOrder b) (dp : 8≤d) (kp : 17≤k)
    (tests : List (BulkVacancy D.roster.templates))
    (bound : ∀ W∈tests,W.Bound d) (many : tests.length≤(hostOrder b)^k) :
    ∃ P : PaidOrdinaryAtoms D.roster.templates,
      P.choices⊆plan.T ∧ tracks L (D.afterGraph P) D.pending (afterWalls D P) f z₀ ∧
      Census L D.pending (afterWalls D P) δ z ∧
      ∀ W∈tests,Read W P (remain plan.T plan.w) Δ := by
  have good (W) (h : W∈gridD D ++ tests) : W.Bound d := by
    rcases List.mem_append.mp h with e|e
    · exact gridD_bound j0 dp W e
    · exact bound W e
  have small : (gridD D ++ tests).length ≤ (hostOrder b)^(k+1) := by
    rw [List.length_append,Nat.pow_succ]
    have sz := Nat.le_trans (gridD_poly (D:=D) s j0)
      (Nat.pow_le_pow_right (by omega) kp)
    have a := Nat.mul_le_mul_left ((hostOrder b)^k) (show 2≤hostOrder b by omega)
    rw [Nat.mul_two] at a
    exact Nat.le_trans (Nat.add_le_add sz many) a
  obtain ⟨Q⟩ := plan.reading _ good small
  obtain ⟨x,y⟩ := p.result Q.paid (fun _ h => Q.read _ (List.mem_append.mpr (.inl h)))
  exact ⟨Q.paid,Q.legal,x,y,fun _ h => Q.read _ (List.mem_append.mpr (.inr h))⟩

/-- Stage D's actual paid graph, counts, and the reads for frozen future F gates and both signed sides come from one repaired matching. -/
theorem pay_gridD_frequency_reads {f u : Nat} {rates : Literal b j→Rat} {z₀ : Rat}
    (J : FProgram (hostOrder b) f u) (side : Fin (hostOrder b)→Bool)
    (plan : MenuPlan D.roster.templates 8 18 Δ)
    (p : DForecast D (remain plan.T plan.w) rates δ z₀ z Δ)
    (s : 16≤hostOrder b) (j0 : j≤hostOrder b) (f0 : f≤hostOrder b) :
    ∃ P : PaidOrdinaryAtoms D.roster.templates, P.choices⊆plan.T ∧
      tracks L (D.afterGraph P) D.pending (afterWalls D P) rates z₀ ∧
      Census L D.pending (afterWalls D P) δ z ∧
      ∀ W∈frequencyTests D.roster.templates J side G, Read W P (remain plan.T plan.w) Δ := by
  let T := frequencyTests D.roster.templates J side G
  have bound := frequency_bound D.roster.templates J side G (show 2≤8 by decide)
  have many : T.length≤(hostOrder b)^17 := by
    let N := hostOrder b
    have big : 16*N≤N^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ s
    have f1 : f*2+N*2≤N^2 := by dsimp [N] at *; omega
    have a : N+1≤N^2 := by dsimp [N] at *; omega
    have k := Nat.mul_le_mul f1 (Nat.pow_le_pow_left a 2)
    rw [←Nat.pow_mul,←Nat.pow_add] at k
    exact Nat.le_trans (Nat.le_trans (frequency_size ..) k)
      (Nat.pow_le_pow_right (by dsimp [N]; omega) (by decide))
  obtain ⟨P,legal,tr,rows,rd⟩ := pay_gridD_with plan p s j0 (by decide)
    (by decide) T bound many
  exact ⟨P,legal,tr,rows,rd⟩

/-- Stage D's actual paid graph, counts, and the reads for every
frozen future F gate come from one repaired matching. -/
theorem pay_gridD_gate_reads {f u : Nat} {rates : Literal b j→Rat} {z₀ : Rat}
    (J : FProgram (hostOrder b) f u) (side : Fin (hostOrder b)→Bool)
    (plan : MenuPlan D.roster.templates 8 18 Δ)
    (p : DForecast D (remain plan.T plan.w) rates δ z₀ z Δ)
    (s : 16≤hostOrder b) (j0 : j≤hostOrder b) (f0 : f≤hostOrder b) :
    ∃ P : PaidOrdinaryAtoms D.roster.templates, P.choices⊆plan.T ∧
      tracks L (D.afterGraph P) D.pending (afterWalls D P) rates z₀ ∧
      Census L D.pending (afterWalls D P) δ z ∧
      ∀ a c (Y : List (Fin (hostOrder b))), Y.Nodup → Y.length≤2 →
        Read (menu D.roster.templates G (J.staticGate side a c 0) Y) P
          (remain plan.T plan.w) Δ := by
  obtain ⟨P,legal,tr,rows,rd⟩ := pay_gridD_frequency_reads J side plan p s j0 f0
  refine ⟨P,legal,tr,rows,?_⟩
  intro a c Y nd len
  exact rd _ (List.mem_flatMap.mpr ⟨_,mem_program J side a c,
    List.mem_map.mpr ⟨Y,(position_mem _).mpr ⟨nd,len⟩,rfl⟩⟩)

end BHPT.PathCase.StageG
