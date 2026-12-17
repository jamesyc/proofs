module
public import BHPT.PathChestBandInputs

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine Engine.Linear Engine.Cascade
variable {b j r g n t H P Q W N : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {S : List (Fin j × Fin b)} {F : FStock L j} {M : Fin j → List (Fin (hostOrder b))}
  {J : FProgram (hostOrder b) g n} {p : Rat}

/-! Deterministic transfer from E all the way through the
physical payment of every residual J0 demand. -/

theorem pay_terminal (q : J.FReceipt G L S M) (large : cutoff t ≤ b)
    (few : permitted b g t) (pre : Prepared t L G S M r W N)
    (active : ∀ e ∈ G.edges, e.low ≠ L.special ∧ e.high ≠ L.special)
    (stock : G.edges.length = 3*S.length + 11*n) :
    Nonempty q.terminal.PaidRuns := by
  have cap : chestCutoff t ≤ b := Nat.le_trans (Nat.le_max_left ..) large
  have hb := (chestThresholds (Nat.le_refl _) cap).2.2
  have z := residual_profile pre.feasible large
  have a := residual_bounds pre.feasible large
  have edge := allocation q (by omega) pre.schedule active stock
  have data := pre.measured.measured q (surplus_rates (by omega) edge) z.bounds (by omega)
  have test : Measured q.terminal (pEdge b j r) (slotRate b r W N) (spent b g t) := data
  have bank := final_margin few
  have full := census_projection a z test bank ((unchanged q).mp pre.masks) (input_margin few)
  have links := test.links (links_afforded few)
  exact q.terminal.stage_g full.project (test.pair_band a z (by omega) bank) z
    links.1 links.2 (Nat.le_refl _) cap

/-- The actual stage-F algorithm chooses and pays the long routes;
the chosen F receipt is retained together with the paid middle runs
for the separate original-path splice. -/
theorem finish_E (J : FProgram (hostOrder b) g n) (large : cutoff t ≤ b)
    (few : permitted b g t) (pre : Prepared t L G S M r W N)
    (side : Fin (hostOrder b) → Bool)
    (sl : ∀ x, side (L.left.toFun x) = false) (sr : ∀ x, side (L.right.toFun x) = true)
    (C reserve freeCap forcedCap rounds : Nat)
    (menu : J.CorrectionStock G side (L.pendingPairs S) C reserve freeCap forcedCap rounds)
    (active : ∀ e ∈ G.edges, e.low ≠ L.special ∧ e.high ≠ L.special)
    (noMate : ∀ x, L.arc (x,x) ∉ G.edges)
    (unique : S.Nodup) (stock : G.edges.length = 3*S.length + 11*n) :
    ∃ q : J.FReceipt G L S M, Nonempty q.terminal.PaidRuns := by
  obtain ⟨q⟩ := J.finish_actual L G S M side sl sr C reserve freeCap forcedCap rounds
    menu active noMate unique stock
  exact ⟨q,pay_terminal q large few pre active stock⟩

end BHPT.PathCase.StageG
