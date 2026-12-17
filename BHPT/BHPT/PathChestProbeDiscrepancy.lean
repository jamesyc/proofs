module
public import BHPT.PathChestProbeBalance

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.Coins BHPT.AtomPrep BHPT.Binary BHPT.Nibble NativeSplit WeightedSplit

variable {v g j K c d : Nat} {S : Fin j → AtomTemplate v g}
  {T : List (AtomChoice S)} {w : Fin T.length → Rat}
  {D μ τ h e E ε : Rat} {ω : BulkSite v g j → Bool}

variable {ι : Type}

namespace Wire
variable {Y : List ι} {Z : List (Wire v g j ι)}

open BHPT.SmallCore


theorem int_small (z : Int) (r : Nat) (k : Box (z:Rat) (r:Rat)) :
    z.natAbs ≤ r := by
  have l : -(r:Int) ≤ z :=
    Rat.intCast_le_intCast.mp (by rw [Rat.intCast_neg,Rat.intCast_natCast]; exact k.1)
  have h : z ≤ (r:Int) :=
    Rat.intCast_le_intCast.mp (by rw [Rat.intCast_natCast]; exact k.2)
  omega

noncomputable def sideQuote (S : Fin j→AtomTemplate v g)
    (s : Fin v→Bool) (G : Graph v) (x : Fin v)
    (q : BulkSite v g j→Rat) (b : Bool) :=
  (menu S G (sideGood s x b) [x]).score q

theorem read_discrepancy (r : Nat) (P : PaidOrdinaryAtoms S) (G : Graph v)
    (s : Fin v→Bool) (x : Fin v) (A B : List (Fin v × Fin v))
    (q : BulkSite v g j→Rat) {Δ : Rat}
    (read : ∀ b,Read (menu S G (sideGood s x b) [x]) P q Δ)
    (fit : Box (sideQuote S s G x q true - sideQuote S s G x q false -
        (endIncidence x A:Rat) + (signedJobs s x B:Rat)) ((4*r:Nat)-2*Δ*v)) :
    (FDiscrepancy s (GraphRemainder G (P.choices.flatMap AtomChoice.edges)) A B x).natAbs
      ≤ 4*r := by
  have test (b : Bool) : Box
      ((amount s x b (GraphRemainder G (P.choices.flatMap AtomChoice.edges)):Rat) -
       sideQuote S s G x q b) (Δ*(v:Rat)) :=
    read_menu _ _ _ _ (read b)
  apply int_small _ _
  rw [FDiscrepancy,stock_counts,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_sub,
    Rat.intCast_natCast,Rat.intCast_natCast,Rat.intCast_natCast]
  obtain ⟨u,v'⟩ := test true
  obtain ⟨h,k⟩ := test false
  obtain ⟨f,g'⟩ := fit
  exact ⟨by grind only,by grind only⟩

end Wire


end BHPT.PathCase.StageG
