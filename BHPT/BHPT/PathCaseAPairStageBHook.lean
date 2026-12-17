module
public import BHPT.PathCaseAScopedExterior
public import BHPT.PathCaseABoardSlotPressure
public import BHPT.PathCaseMultiplicityUniformRole
public import BHPT.PathCaseMultiplicityReadyBoard

@[expose] public section

/-! Uniform finite-order P3 payment with scoped real masks. All
original earlier watches and the physical Stage B pairing count
come from one winner, not one winner per test. -/
namespace BHPT.AtomPrep.Parity.Program
open Coins Nibble Binary PathCase StageG CPanel Decomp PinMerge BulkBoard

theorem prepared_native_scoped_all_tickets_eventual (K c C h d : Nat) (amp floor μ κ ε : Rat)
    (amp0 : 0≤amp) (floor0 : 0<floor) (μ0 : 0<μ) (κ1 : 1≤κ) (ε0 : 0<ε) :
    ∃ cutoff : Nat,∀ {b g w l : Nat},cutoff≤hostOrder b →
    ∀ {F : Family g} {W : Batch F}
      (S : Program W K w l (hostOrder b)) {J₀ : (i : Fin g)→BarePacking (W.family i)}
      (plans : Plans J₀) (high : 2≤baseCut w K (hostOrder b)) (ok : ∀ i,(S.plans i).Allowed (plans i))
      (I : S.D.Installed (hostOrder b))
      {R : (S.trim plans high ok).body.Expansion} (B : BulkBoard R (hostOrder b) c)
      (clean : R.clean (S.flagged plans high ok))
      (_amp : B.amp=amp) (_floor : B.floor=floor) (_min : B.μ=μ)
      {n bb t : Nat} {keep : NativePort (hostOrder b) g→Bool}
      (_bits : ∀ a,(B.status a).protectedBit= !(keep a))
      (tests : List (BulkWatch B.job)),
    let M := S.pathChanges plans high ok clean B
    B.Ready M C h n d bb t κ ε tests →
    ∀ {limit : Fin g→Nat}, (S.trim plans high ok).body.Costed w (hostOrder b) limit →
    (∀ i y,B.occupation M i y≤1) →
    (∀ f,B.wholeAt M f≤1) →
    (_fit : Fits b W.family) →
    ∀ scope : ScopedActivation (B.policyAt M false) (B.policyAt M true) B.status B.tape
      (R.table I.label I.slotOK I.edgeOK),
    ∃ Q : B.Built M keep tests ε,∀ x y,x≠y→
      (tickets plans).countP (actualPairHit (S.exterior_from_scoped plans high ok I B M scope Q) x y)
        ≤fourthUp (hostOrder b)+11 := by
  let role := fixedRoleCap amp floor μ
  obtain ⟨N,go⟩ := prepared_board_all_tickets_eventual K c C h d amp floor μ κ ε role
    amp0 floor0 μ0 κ1 ε0 (fixedRoleCap_nonneg amp floor μ amp0 floor0 μ0)
  refine ⟨N,?_⟩
  intro b g w l hN F W S J₀ plans high ok I R B clean ae fe me n bb t keep bits tests M ready limit
    cost slots edges fit scope
  have loose : ∀ a,(B.cell a).Loose (M a) := S.pathChanges_loose plans high ok clean B
  have bound := B.fixedRoleCap_pays
  have roles : B.floor⁻¹+roleError K B.amp B.floor B.δ B.error B.ε B.μ≤role := by
    simpa only [role,ae,fe,me] using bound
  clear cost
  exact go hN S plans high ok I B clean ae fe me roles bits tests
    (S.exterior_from_scoped plans high ok I B M scope)
    (S.exterior_from_scoped_endpoint plans high ok I B M scope)
    ready slots edges loose (.inr (actual_ticket_budget plans fit))

theorem prepared_native_scoped_pressure_eventual (K c C h d : Nat) (amp floor μ κ ε : Rat)
    (amp0 : 0≤amp) (floor0 : 0<floor) (μ0 : 0<μ) (κ1 : 1≤κ) (ε0 : 0<ε) :
    ∃ cutoff : Nat,∀ {b g w l : Nat},cutoff≤hostOrder b →
    ∀ {F : Family g} {W : Batch F}
      (S : Program W K w l (hostOrder b)) {J₀ : (i : Fin g)→BarePacking (W.family i)}
      (plans : Plans J₀) (high : 2≤baseCut w K (hostOrder b)) (ok : ∀ i,(S.plans i).Allowed (plans i))
      (I : S.D.Installed (hostOrder b))
      {R : (S.trim plans high ok).body.Expansion} (B : BulkBoard R (hostOrder b) c)
      (clean : R.clean (S.flagged plans high ok))
      (_amp : B.amp=amp) (_floor : B.floor=floor) (_min : B.μ=μ)
      {n bb t : Nat} {keep : NativePort (hostOrder b) g→Bool}
      (_bits : ∀ a,(B.status a).protectedBit= !(keep a))
      (tests : List (BulkWatch B.job)),
    let M := S.pathChanges plans high ok clean B
    B.Ready M C h n d bb t κ ε tests →
    ∀ {limit : Fin g→Nat}, (S.trim plans high ok).body.Costed w (hostOrder b) limit →
    (∀ i y,B.occupation M i y≤1) →
    (∀ f,B.wholeAt M f≤1) →
    (_fit : Fits b W.family) →
    ∀ scope : ScopedActivation (B.policyAt M false) (B.policyAt M true) B.status B.tape
      (R.table I.label I.slotOK I.edgeOK),
    ∃ Q : B.Built M keep tests ε,∀ x y,x≠y→
      (allSevenPairs (S.exterior_from_scoped plans high ok I B M scope Q)).countP (pairTest x y)
        ≤fourthUp (hostOrder b)+11 := by
  obtain ⟨N,go⟩ := prepared_native_scoped_all_tickets_eventual K c C h d amp floor μ κ ε amp0 floor0 μ0 κ1 ε0
  refine ⟨N,?_⟩
  intro b g w l hN F W S J₀ plans high ok I R B clean ae fe me n bb t keep bits tests M ready limit
    cost slots edges fit scope
  obtain ⟨Q,cap⟩ := go hN S plans high ok I B clean ae fe me bits tests ready cost slots edges fit scope
  exact ⟨Q,crop_hit_to_seven (S.exterior_from_scoped plans high ok I B M scope Q) _ cap⟩

end BHPT.AtomPrep.Parity.Program
