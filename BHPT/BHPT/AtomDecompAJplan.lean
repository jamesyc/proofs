module
public import BHPT.AtomDecompAIwriters

@[expose] public section

/-! A pin column library chosen before the crop and before the
raw realization. The input contains a list of trial laws, not a
realized topology, a selected parent word or a boundary labeling. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary PinColor BulkPattern
variable {v g c : Nat}

structure PinLibrary (P : BulkPaint v g c) where
  ink : BulkInk c
  roster : List (HubPlacement v g)
  reach : Nat
  ground : BulkGround (rosterHome roster) reach
  floor : Rat
  positive : 0<floor
  small : floor≤1
  supply : InkSupply P ink ground floor
  p : Rat
  writers : List (BulkWriter v p)
  amp : Rat
  one : 1≤amp

namespace PinLibrary
variable {P : BulkPaint v g c} (S : PinLibrary P) (K : Nat)

theorem amp0 : 0≤S.amp := Rat.le_trans (by decide) S.one

def gate (h : HubPlacement v g) (y : Fin v) (X : BulkPattern v) : Prop :=
  (pins X).length≤3 ∧ y∈pins X ∧ y∉S.ground.banned (.inr h.guest)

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

noncomputable abbrev Price (X : BulkPattern v) :=
  {p // p∈BulkWriter.table S.writers K S.amp X}

noncomputable def probe (h : HubPlacement v g)
    (y : Fin v) (first : Bool) (X : BulkPattern v) (b : S.gate h y X)
    (f : S.Price K X) : BulkTip P h :=
  (S.line y X b.2.1).test h first f.val
    (S.amp^(pins X).length) (Rat.pow_nonneg S.amp0)
    (BulkWriter.table_box S.writers K S.amp X f.val f.property)

end PinLibrary
end BHPT.AtomPrep.PinMerge
