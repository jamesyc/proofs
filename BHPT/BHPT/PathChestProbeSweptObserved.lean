module
public import BHPT.PathChestProbeSweptAfter

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep

variable {c d k b : Nat}

variable {n m t : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {A : Exterior C b}
  (U : Orders c d k)
  (S : Sweep A)
  {D : DBook A L S.remainder (U.middle b) (U.pending b)} {P : PaidOrdinaryAtoms D.roster.templates}
  {E : EBook A (D.afterGraph P) t}
  {J : FProgram (hostOrder b) (U.long b) n}
  {M : Fin (U.middle b) → List (Fin (hostOrder b))}
  {V : LongRows J A}




theorem pack_DE_with {f : Literal b (U.middle b) → Rat} {z₀ Δ : Rat}
    (large : U.threshold ≤ b) (start : BudgetB A)
    (Cpaid : Sweep.exclusive L A S.W) {B K : Nat}
    (menu : MenuPlan D.roster.templates B (K+1) Δ)
    (plans : DForecast D (remain menu.T menu.w) f (U.finalRates b)
      z₀ (tolerance b U.K) Δ)
    (B0 : 8≤B) (K0 : 17≤K)
    (T : List (BulkVacancy D.roster.templates))
    (bound : ∀ W∈T,W.Bound B) (many : T.length≤(hostOrder b)^K)
    (next : ∀ Q : PaidOrdinaryAtoms D.roster.templates,Q.choices⊆menu.T →
      tracks L (D.afterGraph Q) D.pending (afterWalls D Q) f z₀ →
      (∀ W∈T,Read W Q (remain menu.T menu.w) Δ) →
      Nonempty (EPacket U S D Q V t)) :
    Nonempty (Packing b Fam) := by
  obtain ⟨Q,ok,tracks,rows,tests⟩ := pay_gridD_with menu plans (U.menuLarge large)
    (Nat.div_le_self _ _) B0 K0 T bound many
  obtain ⟨step⟩ := next Q ok tracks tests
  exact pack_E U S large start Cpaid step rows

end BHPT.PathCase.StageG
