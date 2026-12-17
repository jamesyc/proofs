module
public import BHPT.AtomDecompWmenu

@[expose] public section

/-! A single catalogue may mix individual-guest signed tests with
cross-guest predecessor tests. Their payment units are different
even when the same rational error z is requested. -/
namespace BHPT.AtomPrep.AtomDecomposition
open Nibble Decomp
variable {g K N v t e : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {L M : Fin g→Nat} {z C : Rat}

inductive Lens (g : Nat) where
  | guest (i : Fin g)
  | grouped (p : List Hop) (short : p.length≤2)

namespace Lens
def path : Lens g→List Hop
  | .guest _ => []
  | .grouped p _ => p

def places : Lens g→List (Fin g)
  | .guest i => [i]
  | .grouped _ _ => List.finRange g

def spread (N : Nat) : Lens g→Nat
  | .guest _ => N
  | .grouped _ _ => N*N

def observe (q : Lens g) (b : Scaffold.Coefficient F v) : Scaffold.Coefficient F v :=
  match q with
  | .guest i => oneTest i b
  | .grouped _ _ => b

end Lens

def jointPriceLimit (e t K : Nat) (z C : Rat) :=
  max (anchorCutoff t K)
    (max (priceLimit e (5*K) 6 z C) (priceLimit e 24 48 z C))

structure Ready (U : AtomDecomposition F K) (M : Fin g→Nat) (t N e : Nat) (z C : Rat) : Prop where
  big : jointPriceLimit e t K z C≤N
  positive : 0<t
  nonneg : 0≤C
  original : U.Costed t N M
  fits : ∀ i,(F i).order≤N
  bounded : U.NonhubCap (topCut t K N)
  nohub : U.NoHubPredecessor
  few : g≤2*N

namespace Ready
variable (h : U.Ready M t N e z C)
include h

theorem individual : priceLimit e (5*K) 6 z C≤N :=
  Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) h.big)

theorem aggregate : priceLimit e 24 48 z C≤N :=
  Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) h.big)

theorem log_min : 16≤N.log2 :=
  (PinSample.Meter.start_price e z _ h.individual).1

theorem pos : 0<N :=
  Nat.lt_of_not_ge fun hn => by
    have k := h.log_min
    rw [Nat.eq_zero_of_le_zero hn,Nat.log2_zero] at k
    omega

theorem denominator (q : Lens g) : 0<q.spread N := by
  cases q with
  | guest => exact h.pos
  | grouped => exact Nat.mul_pos h.pos h.pos

noncomputable def quote (q : Lens g) (b : Scaffold.Coefficient F v)
    (d : Dominated b (U.tariff q.path) (C/(q.spread N:Rat))) :
    U.Commission N e z (q.observe b) := by
  cases q with
  | guest i =>
    have priced := scale_at_cutoff t K N h.positive (Nat.le_trans (Nat.le_max_left _ _) h.big)
    exact ⟨atOne i (U.tariff []),N,5*K,6,C,h.nonneg,
      guest_price h.original h.fits h.nohub h.pos h.bounded priced.sparse i,d.one i,h.individual⟩
  | grouped p short =>
    exact ⟨U.tariff p,N*N,24,48,C,h.nonneg,
      group_price h.original h.fits h.nohub h.few h.pos h.log_min p short,d,h.aggregate⟩

end Ready
end BHPT.AtomPrep.AtomDecomposition
