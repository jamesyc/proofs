module
public import BHPT.AtomDecompASnames

@[expose] public section

/-! The terminal target in the color schedule is the sum over
exactly the current guest's original endpoint names. -/
namespace BHPT.AtomPrep.AtomDecomposition
open Binary Coins Nibble TerminalMoments PinMerge Decomp
variable {g K v : Nat} {F : Family g} (D : AtomDecomposition F K)

def scheduledTips (E : D.LeafID→EdgeLaw v) : TipPlan D.idList.length v g := ⟨D.treeOf,E⟩

theorem tips_length (h : D.Sound) (E : D.LeafID→EdgeLaw v) (i : Fin g) :
    ((D.scheduledTips E).rows i).length=(D i).terminal.length := by
  let p : Site F→Bool := fun s => decide (s.1=i)
  have eq : (List.finRange D.idList.length).map D.leafAt=D.idList :=
    by simpa only [id_eq,List.map_id] using D.idList_axis id
  have t : ((D.scheduledTips E).rows i).map D.leafAt=D.idList.filter p := by
    have e := congrArg (List.filter p) eq
    rw [List.filter_map] at e
    exact e
  have k := (D.row_exact i).length_eq
  change (D.idList.filter p).length=_ at k
  rw [←t,List.length_map,List.length_map,(D.pending_perm h i).length_eq] at k
  exact k

theorem tips_bound {κ M : Rat} (h : D.Sound) (E : D.LeafID→EdgeLaw v)
    (b : ∀ u,(E u).Envelope κ M) (i : Fin g) (z : Fin v) :
    (D.scheduledTips E).target i z≤SSeat.unit v κ*((D i).terminal.length:Rat) := by
  rw [←D.tips_length (v:=v) h E i]
  exact (D.scheduledTips E).target_room b i z

end BHPT.AtomPrep.AtomDecomposition
