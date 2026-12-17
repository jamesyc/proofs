module
public import BHPT.PathChestProbeDiscrepancy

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


/-- A finite tape yields the genuine F-menu, row commons and signed
debit. Both numerical conditions below use the original menu. -/
structure FrequencyTarget (J : FProgram (hostOrder b) f t)
    (L : SideLayout b) (G : Graph (hostOrder b)) (A : List (Fin j × Fin b))
    (s : Fin (hostOrder b)→Bool) (R : Fin n→AtomTemplate (hostOrder b) m)
    (q : BulkSite (hostOrder b) m n→Rat) (Δ : Rat) (H l r : Nat) : Prop where
  size : ∀ a c (Y : List (Fin (hostOrder b))),Y.Nodup → Y.length≤2 → L.special∉Y →
    ((4*(hostOrder b/H):Nat):Rat)+Δ*(hostOrder b:Rat) ≤
      (menu R G (J.staticGate s a c 0) Y).score q
  common : ∀ x y, x≠y → x≠L.special → y≠L.special → f ≤ l*(goodRows J x y).length
  debit : ∀ x,Box (sideQuote R s G x q true - sideQuote R s G x q false -
    (endIncidence x (L.pendingPairs A):Rat) + (signedJobs s x (requestsOf J):Rat))
    ((4*r:Nat)-2*Δ*(hostOrder b:Rat))

theorem FrequencyTarget.paid {H l r : Nat} {A : List (Fin j × Fin b)}
    {s : Fin (hostOrder b)→Bool} {q : BulkSite (hostOrder b) m n→Rat}
    (f0 : FrequencyTarget J L G A s R q Δ H l r) (P : PaidOrdinaryAtoms R)
    (menus : ∀ a c (Y : List (Fin (hostOrder b))),Y.Nodup → Y.length≤2 → L.special∉Y →
      Read (menu R G (J.staticGate s a c 0) Y) P q Δ)
    (sides : ∀ x c, Read (menu R G (sideGood s x c) [x]) P q Δ) :
    Frequency J L (GraphRemainder G (P.choices.flatMap AtomChoice.edges)) A s H l r := by
  refine ⟨?_,f0.common,fun x => read_discrepancy r P G s x _ _ q (sides x) (f0.debit x)⟩
  intro a c Y nd len z
  have low := (read_menu _ _ _ _ (menus a c Y nd len z)).1
  have start := f0.size a c Y nd len z
  apply Rat.natCast_le_natCast.mp
  change ((4*(hostOrder b/H):Nat):Rat) ≤
    ((PathMenu.eligible (GraphRemainder G (P.choices.flatMap AtomChoice.edges))
      (k:=0) (fun _ => J.staticGate s a c 0) 0 Y).length:Rat)
  grind only

end BHPT.PathCase.StageG
