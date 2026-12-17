module
public import BHPT.SmallCoreSampleExpansion
public import BHPT.SmallCoreGreedyRealize

@[expose] public section

/-! Turn the original chronological placement transition into an
actual uniform draw tree. Each reached trace comes with the very same
physical final state and all per-label edge reservations. -/
namespace BHPT.SmallCore.SampleFactorial
open SafePairs

variable {b p : Nat} {σ τ : Type}

inductive PhysicalTrace (S : RegularGreedy.Placement σ τ b) : σ→List τ→List (Fin b)→σ→Prop
  | finish (s : σ) : PhysicalTrace S s [] [] s
  | step (s : σ) (t : τ) (T : List τ) (a : {x // x∈S.choices s t})
      (tr : List (Fin b)) (last : σ) :
      PhysicalTrace S (S.assign s t a) T tr last→PhysicalTrace S s (t::T) (a.val::tr) last

theorem realize_uniform (S : RegularGreedy.Placement σ τ b) (P : PoolLayout b p)
    (siteOf : τ→Site b p) (I : σ→Prop)
    (choices : ∀ s t, I s→(S.choices s t).Nodup ∧ P.minDenom (siteOf t).pool≤(S.choices s t).length ∧
      ∀ x∈S.choices s t,P.allows (siteOf t).guest (siteOf t).pool x=true)
    (kept : ∀ s t (a : {x // x∈S.choices s t}),I s→I (S.assign s t a))
    (s : σ) (T : List τ) (initial : I s) :
    ∃ R : ForestRun b T.length,actualLayout P R (T.map siteOf) ∧
      ∀ tr,R.Reached tr→∃ last,PhysicalTrace S s T tr last ∧ I last := by
  induction T generalizing s with
  | nil =>
    refine ⟨.finished,trivial,?_⟩
    intro tr h
    cases h
    exact ⟨s,.finish _,initial⟩
  | cons t T ih =>
    let A := S.choices s t
    have access := choices s t initial
    have pos : 0<A.length := Nat.lt_of_lt_of_le (P.pos (siteOf t).pool) access.2.1
    have next (a : {x // x∈A}) :
        ∃ R : ForestRun b T.length,actualLayout P R (T.map siteOf) ∧
          ∀ tr,R.Reached tr→∃ last,PhysicalTrace S (S.assign s t a) T tr last ∧ I last :=
      ih (S.assign s t a) (kept s t a initial)
    let cont := fun a => Classical.choose (next a)
    refine ⟨.draw A pos access.1 cont,⟨access.2.1,access.2.2,
      fun a => (Classical.choose_spec (next a)).1⟩,?_⟩
    intro tr reached
    cases reached with
    | @step _ _ _ _ _ a tr reach =>
      obtain ⟨last,physical,invariant⟩ := (Classical.choose_spec (next a)).2 tr reach
      exact ⟨last,PhysicalTrace.step _ _ _ a _ _ physical,invariant⟩

/-- Subset expansion lifts from the reached draw to the actual physical
assignment chain with intact state invariant. -/
theorem realize_expanding_sample (S : RegularGreedy.Placement σ τ b) (P : PoolLayout b p)
    (siteOf : τ→Site b p) (I : σ→Prop)
    (choices : ∀ s t, I s→(S.choices s t).Nodup ∧ P.minDenom (siteOf t).pool≤(S.choices s t).length ∧
      ∀ x∈S.choices s t,P.allows (siteOf t).guest (siteOf t).pool x=true)
    (kept : ∀ s t (a : {x // x∈S.choices s t}),I s→I (S.assign s t a))
    (s : σ) (T : List τ) (initial : I s) (A density ζ : Rat) (aLarge : 2560≤A)
    (density0 : 0<density) (ζ0 : 0≤ζ) (tiny : ζ≤density/1000000000) (b0 : 0<b)
    (perGuest : ∀ i,A≤guestMass (T.map siteOf) i ∧ guestMass (T.map siteOf) i≤(101:Rat)/100*A)
    (smallFloor : ∀ j,(b:Rat)≤23000*(P.minDenom j:Rat))
    (largeFloor : ∀ j,(99:Rat)/100*density*(P.poolSize j:Rat)≤(P.minDenom j:Rat))
    (cellPay : ∀ i j,siteMass (T.map siteOf) i j≤(1001:Rat)/1000*A*(P.poolSize j:Rat)/(b:Rat))
    (rectangles : ∀ (X Y : List (Fin b)),X.Nodup→Y.Nodup→∀ j,
      rowMass X (fun i => hitCountIn P i j Y)≤
        density*(X.length:Rat)*((P.inPool j Y).length:Rat)+ζ*(P.poolSize j:Rat)*(P.poolSize j:Rat)) :
    ∃ last tr,PhysicalTrace S s T tr last ∧ I last ∧
      ∀ (X Y : List (Fin b)),X.Nodup→Y.Nodup→X.length=Y.length→X.length≤b/2→
        (1:Rat)/5*A*(X.length:Rat)≤(originalHits (T.map siteOf) tr X (complementary Y)).sum := by
  obtain ⟨R,real,placed⟩ := realize_uniform S P siteOf I choices kept s T initial
  obtain ⟨tr,reached,cuts⟩ := native_sample_expansion P R (T.map siteOf) real A density ζ aLarge density0 ζ0 tiny b0
    perGuest smallFloor largeFloor cellPay rectangles
  obtain ⟨last,physical,invariant⟩ := placed tr reached
  exact ⟨last,tr,physical,invariant,cuts⟩

end BHPT.SmallCore.SampleFactorial
