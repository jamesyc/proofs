module
public import BHPT.PathChestProbeDGrid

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


structure DForecast (D : DBook I L G j q)
    (u : BulkSite (hostOrder b) m (DBook.keys j q).length→Rat)
    (f : Literal b j → Rat) (δ : Role→Rat) (z₀ z Δ : Rat) : Prop where
  edges : PanelTarget D.roster.templates L (guestOwner D) G D.pending (freeWalls D) u f z₀ Δ
  rows : RowTarget D u δ z Δ

variable {T : List (AtomChoice D.roster.templates)} {w : Fin T.length→Rat}
    {f : Literal b j→Rat} {z₀ : Rat}

theorem DForecast.result (p : DForecast D (remain T w) f δ z₀ z Δ)
    (P : PaidOrdinaryAtoms D.roster.templates)
    (read : ∀ W∈gridD D,Read W P (remain T w) Δ) :
    tracks L (D.afterGraph P) D.pending (afterWalls D P) f z₀ ∧
    Census L D.pending (afterWalls D P) δ z := by
  have h := p.edges.run P (fun _ q => read _ (List.mem_append.mpr (.inl q)))
  refine ⟨?_,(p.rows.actual P (fun _ q => read _ (List.mem_append.mpr (.inr q)))).census⟩
  intro W ok
  rw [←marked_count]
  exact h W ok

/-- No D→E post-assignment hypotheses. Remainder and wall carry
the actual matched edges and slot debits. -/
theorem pay_gridD
    (plan : MenuPlan D.roster.templates 8 17 Δ)
    (p : DForecast D (remain plan.T plan.w) f δ z₀ z Δ)
    (s : 16≤hostOrder b) (j0 : j≤hostOrder b) :
    ∃ P : PaidOrdinaryAtoms D.roster.templates,
      P.choices⊆plan.T ∧ tracks L (D.afterGraph P) D.pending (afterWalls D P) f z₀ ∧
      Census L D.pending (afterWalls D P) δ z := by
  obtain ⟨Q⟩ := plan.reading (gridD D) (gridD_bound j0 (by decide)) (gridD_poly s j0)
  exact ⟨Q.paid,Q.legal,p.result Q.paid Q.read⟩

end BHPT.PathCase.StageG
