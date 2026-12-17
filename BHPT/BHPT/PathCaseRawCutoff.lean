module
public import BHPT.SharedDyadicSize
public import BHPT.BinaryInitialSampling
public import BHPT.BinaryExposureControls

@[expose] public section

/-! One common finite protected-colour experiment with an explicit
cutoff. No choice of an existential eventual-size witness is made. -/

namespace BHPT.PathCase

open Coins Nibble TerminalMoments

def rawSizeBound (K : Nat) (z A : Rat) : Rat := DyadicSize.cost K z A

def rawCutoff (K : Nat) (z A : Rat) : Nat := DyadicSize.cutoff K z A

theorem rawSizeReady (K : Nat) (z A : Rat) (N : Nat) (large : rawCutoff K z A ≤ N) :
    SizeReady N K z A := DyadicSize.ready K z A N large

theorem chooseRawExplicit
    (K : Nat) (A z : Rat) (A0 : 0≤A) (z0 : 0<z)
    (N : Nat) (large : rawCutoff K z A ≤ N)
    {α ι : Type} [DecidableEq α] (L : List α) (p : α→Rat) (T : List ι)
    (test : ι→(α→Bool)→Rat) (d : ι→α→Rat)
    (nd : L.Nodup) (law : ∀ a∈L,0≤p a ∧ p a≤1) (size : T.length≤N^K)
    (width : ∀ t∈T,∀ a∈L,HasWidth (test t) a (d t a) ∧ d t a≤A/(N:Rat))
    (variance : ∀ t∈T,(L.map fun a => p a*d t a*d t a).sum≤A/(N:Rat)) :
    ∃ ω∈outcomes L,∀ t∈T, -z<test t ω-expectation p L (test t) ∧
      test t ω-expectation p L (test t)<z := by
  have ready := rawSizeReady K z A N large
  exact sample_of_size_ready A0 z0 ready L p T test nd law size
    (fun t ht => ⟨d t,width t ht,variance t ht⟩)

/-- Normalize disjoint unit reads on one raw A tape with a single
explicit cutoff. Tests need not be mutually independent. -/
theorem chooseRawUnits
    (K r b : Nat) (z : Rat) (z0 : 0<z) (N : Nat) (large : rawCutoff K z (1+(r:Rat)*b) ≤ N)
    {α ι : Type} [DecidableEq α] (L : List α) (p : α→Rat) (T : List ι)
    (rows : ι → List (TestTerm α))
    (nd : L.Nodup) (law : ∀ a∈L,0≤p a ∧ p a≤1) (size : T.length≤N^K)
    (lengths : ∀ t∈T,(rows t).length≤b*N)
    (rank : ∀ t∈T,∀ a∈rows t,a.weight≤(1:Rat)/(N:Rat) ∧ a.bits.length≤r)
    (separate : ∀ t∈T,∀ a∈L,((rows t).filter fun w => w.inspects a).length≤1) :
    ∃ ω∈outcomes L,∀ t∈T, -z<score (rows t) ω-expectation p L (score (rows t)) ∧
      score (rows t) ω-expectation p L (score (rows t))<z := by
  have rb : 0≤(r:Rat)*(b:Rat) := Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
  have A0 : 0≤(1:Rat)+(r:Rat)*(b:Rat) := by grind
  have sr := rawSizeReady K z (1+(r:Rat)*b) N large
  have N0 : 0<N := by have h := Nat.log2_le_self N; have b := sr.1; omega
  apply sample_of_size_ready A0 z0 sr L p T (fun t => score (rows t)) nd law size
  intro t ht
  obtain ⟨e⟩ := isolated_exposure_bound L p N r b 1 N0 (by decide) nd law (rows t)
    (lengths t ht) (rank t ht) (separate t ht)
  exact ⟨e.width, by simpa only [Rat.mul_one, Rat.div_def] using e.each,
    by simpa only [Rat.mul_one, Rat.div_def] using e.square⟩

end BHPT.PathCase
