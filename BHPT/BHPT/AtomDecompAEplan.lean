module
public import BHPT.AtomDecompADticket

@[expose] public section

/-! Static pin-column plan. It contains the unlabelled trial laws and
the public ban relation. In particular there is no paint realization,
winner list, color tape, assigned host or post-exposure admission. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary PinColor BulkPattern
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}

structure PinSurvey (R : D.Expansion) (P : BulkPaint v g c) where
  ink : BulkInk c
  roster : List (HubPlacement v g)
  reach : Nat
  ground : BulkGround (rosterHome roster) reach
  floor : Rat
  positive : 0<floor
  small : floor≤1
  supply : InkSupply P ink ground floor
  p : Rat
  law : Fin D.jobs.length→EdgeLaw v
  trials : ∀ a,TrialBounds (law a) p
  amp : Rat
  one : 1≤amp
  bounded : (v:Rat)*p≤amp

namespace PinSurvey
variable {P : BulkPaint v g c} {R : D.Expansion} (S : PinSurvey R P)

abbrev Jobs (D : AtomDecomposition F K) := Fin D.jobs.length

noncomputable abbrev blank (R : D.Expansion) (y : Fin v) (a : Jobs D) :=
  BulkSeed.emptyRow (R:=R) y a

theorem amp0 : 0≤S.amp := Rat.le_trans (by decide) S.one

def gate (h : HubPlacement v g) (a : Jobs D) (y : Fin v) (X : BulkPattern v) : Prop :=
  X.length=(blank R y a).free ∧ (pins X).length≤3 ∧ y∈pins X ∧
    y∉S.ground.banned (.inr h.guest)

def line (y : Fin v) (X : BulkPattern v) (hit : y∈pins X) : BulkLink P where
  target := y
  ink := S.ink.ordinaryEdge
  ban := (pins X).flatMap fun t => S.ground.banned (.inl t)
  loop := List.mem_flatMap.mpr ⟨_,hit,S.ground.inside _ _ (radius_self _ _ _)⟩
  floor := S.floor
  floor0 := S.positive
  floor1 := S.small
  supply u m d := S.supply.edge y u ((S.ground.reverse_clear _ _).mpr m y hit)
    d S.ink.ordinaryEdge (.inl rfl)

noncomputable def probe (h : HubPlacement v g) (a : Jobs D)
    (y : Fin v) (first : Bool) (X : BulkPattern v) (b : S.gate h a y X) :
    BulkTip P h :=
  (S.line y X b.2.2.1).test h first
    (unitPrice (BulkSeed.rooted (R:=R) y a) (S.trials a) X)
    (S.amp^(pins X).length) (Rat.pow_nonneg S.amp0)
    (unit_price_bound _ _ (R.free_pos (BulkSeed.filler y) (fun _ _ => false) (fun _ => false) a) X b.1 S.amp S.bounded)

end PinSurvey
end BHPT.AtomPrep.PinMerge
