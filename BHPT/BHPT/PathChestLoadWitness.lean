module
public import BHPT.PathChestLoadProduction

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.Coins BHPT.AtomPrep BHPT.Binary BHPT.Nibble NativeSplit WeightedSplit

variable {v g j K c d : Nat} {S : Fin j → AtomTemplate v g}
  {T : List (AtomChoice S)} {w : Fin T.length → Rat}
  {D μ τ h e E ε : Rat} {ω : BulkSite v g j → Bool}


def touched (W : BulkVacancy S) (ω : BulkSite v g j → Bool) :=
  W.terms.countP (fun a => a.any fun x => !ω x)

def transferError (d : Nat) (h e ε : Rat) :=
  ε + (d:Rat)^2*(3*h+3*e)

/-- A repaired literal vacancy sum against the **original** menu,
not the tilted list surviving the reserve tape. -/
def Read (W : BulkVacancy S) (P : PaidOrdinaryAtoms S)
    (a : BulkSite v g j → Rat) (Δ : Rat) :=
  Box (W.actual P.choices - W.score a) (Δ*(v:Rat))

theorem TapePrice.vacancy (p : TapePrice T w h e ω)
    (W : BulkVacancy S) (s : W.Bound d) (P : PaidOrdinaryAtoms S)
    (live : Box (W.actual P.choices - W.score (atTape T w h ω)) (ε*(v:Rat)))
    (bad : (touched W ω:Rat) ≤ (d:Rat)^2*((2*h+e)*v)) :
    Read W P (remain T w) (transferError d h e ε) := by
  have q : 0 ≤ h+2*e := by have := p.h0; have := p.e0;grind
  have x := vacancy_menu_transfer W (atTape T w h ω) (remain T w) ω d (h+2*e)
    q p.units p.local_drift (fun a ha => (s.shape a ha).1)
  have y := live.add x
  rw [show W.actual P.choices - W.score (atTape T w h ω) +
      (W.score (atTape T w h ω) - W.score (remain T w)) =
      W.actual P.choices - W.score (remain T w) by grind only] at y
  apply y.weaken
  have a := Rat.natCast_le_natCast.mpr s.length
  rw [Rat.natCast_mul] at a
  have f := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right a (Rat.natCast_nonneg (a:=d))) q
  unfold transferError
  unfold touched at bad
  grind only

end BHPT.PathCase.StageG
