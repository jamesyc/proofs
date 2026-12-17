module
public import BHPT.PathChestProbeSweptE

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




theorem paid_E_live (large : U.threshold ≤ b) (start : BudgetB A)
    (Cpaid : Live L S.remainder)
    (packet : EPacket U S D P V t)
    (census : Census L D.pending (afterWalls D P) (U.finalRates b) (tolerance b U.K)) :
    Nonempty (PaidCrops A) := by
  have clean : Live L (D.afterGraph P) :=
    Cpaid.inherit_sub (fun _ e => (Hall.mem_without.mp e).1)
  obtain ⟨R,actual,obs,phys⟩ :=
    pay_gridE packet.menu packet.stats clean packet.tasks.sl packet.tasks.sr packet.ok
      (U.menuLarge large) (Nat.div_le_self _ _) (Nat.div_le_self _ _)
  exact swept_paid_paths_live U S large start Cpaid packet.names packet.separation R
    packet.tasks actual packet.debit obs phys census

theorem pack_E_live (large : U.threshold ≤ b) (start : BudgetB A)
    (Cpaid : Live L S.remainder)
    (packet : EPacket U S D P V t)
    (census : Census L D.pending (afterWalls D P) (U.finalRates b) (tolerance b U.K)) :
    Nonempty (Packing b Fam) := by
  obtain ⟨paid⟩ := paid_E_live U S large start Cpaid packet census
  exact paid.finish

theorem pack_E (large : U.threshold ≤ b) (start : BudgetB A)
    (Cpaid : Sweep.exclusive L A S.W)
    (packet : EPacket U S D P V t)
    (census : Census L D.pending (afterWalls D P) (U.finalRates b) (tolerance b U.K)) :
    Nonempty (Packing b Fam) :=
  pack_E_live U S large start (S.clean Cpaid) packet census

/-- The D→E bridge may depend on D's realized physical incidences
and slot masks. No separate D census is required of the caller. -/
theorem pack_DE {f : Literal b (U.middle b) → Rat} {z₀ Δ : Rat}
    (large : U.threshold ≤ b) (start : BudgetB A)
    (Cpaid : Sweep.exclusive L A S.W)
    (menu : MenuPlan D.roster.templates 8 17 Δ)
    (plans : DForecast D (remain menu.T menu.w) f (U.finalRates b)
      z₀ (tolerance b U.K) Δ)
    (next : ∀ Q : PaidOrdinaryAtoms D.roster.templates,Q.choices⊆menu.T →
      tracks L (D.afterGraph Q) D.pending (afterWalls D Q) f z₀ →
      Nonempty (EPacket U S D Q V t)) :
    Nonempty (Packing b Fam) := by
  obtain ⟨Q,ok,tracks,rows⟩ := pay_gridD menu plans (U.menuLarge large) (Nat.div_le_self _ _)
  obtain ⟨step⟩ := next Q ok tracks
  exact pack_E U S large start Cpaid step rows

end BHPT.PathCase.StageG
