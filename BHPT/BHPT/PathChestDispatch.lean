module
public import BHPT.PathChestOuterPack

@[expose] public section

/-! Redistributing the selected labels across each row's old paths
does not change the physical measurements or terminal-index inventory.
In particular no new favourable draw is used by the boundary bound. -/
namespace BHPT.PathCase.StageG.Arm
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (D : DBook I L G j q)

local notation "V" => Fin (hostOrder b)

variable (X : Fin j→DHall.Assignment q)

theorem task_fixed : task (D.redispatch X).pending = task D.pending := by
  funext i z
  simp only [task,pending_iff _ _ false,DBook.newMask_receipt]
  rfl

theorem rows_fixed {before : Role→Rat} {r : Rat}
    (rows : actualRows L D.pending (freeWalls D) before r) :
    actualRows L (D.redispatch X).pending (freeWalls (D.redispatch X)) before r := by
  have same (i) : rowTerm L (D.redispatch X).pending (freeWalls (D.redispatch X)) i =
      rowTerm L D.pending (freeWalls D) i := by
    funext s
    rcases s with ⟨_|_|_,x⟩
    · rfl
    · rfl
    · exact congrFun (congrFun (task_fixed D X) i) x
  intro W hw
  simp only [same]
  exact rows W hw

theorem tracks_fixed {f : Literal b j→Rat} {r : Rat}
    (pre : tracks L G D.pending (freeWalls D) f r) :
    tracks L G (D.redispatch X).pending (freeWalls (D.redispatch X)) f r := by
  have same : beforeBit L G (D.redispatch X).pending (freeWalls (D.redispatch X)) =
      beforeBit L G D.pending (freeWalls D) := by
    funext a
    cases a with
    | task i => exact congrFun (task_fixed D X) i
    | cross i t => cases t <;> rfl
    | _ => rfl
  intro W hw
  unfold beforeCount
  rw [same]
  exact pre W hw

theorem observation_fixed {o a χ z : Rat} (obs : Observation D o a χ z) :
    Observation (D.redispatch X) o a χ z := by
  refine ⟨obs.old,?_⟩
  intro i x hx
  have h := obs.hits i x hx
  unfold neighbors at *
  rw [DBook.anchor_adjacent_count] at h ⊢
  exact h

theorem distribute {cap p : Nat} (stock : j<(p+1)*cap) (wide : 4*p≤q) :
    ∃ X : Fin j→DHall.Assignment q, ∀ x y,DHall.hits (D.redispatch X).links x y≤cap := by
  obtain ⟨chosen,h⟩ := DHall.assign_all D.row cap p stock wide
  exact ⟨chosen,by rwa [D.links_redispatch]⟩

end BHPT.PathCase.StageG.Arm
