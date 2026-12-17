module
public import BHPT.PathChestProbeList

@[expose] public section

namespace BHPT.PathCase.Engine.Measure
open Linear Round Vacancy Cascade Coins
variable {b j k : Nat} {C : Chest b j} {A : Direction b} {p h : Rat} {δ : Role → Rat}
  {E R : ArcStock b} {M I O : List (Fin b)} {c : Role} {x y z : Fin b}
  {D : List (Trio b)} {L K : List (Triangle b)} {g : Option (Fin j)}

/-! Each probe is a row of disjoint outgoing arc choices from a
fixed vertex. Every triangle containing that vertex is met by
exactly one such choice. -/

def tip (c : Role) (x y : Fin b) (f : Trio b → Bool) : Cue b :=
  ⟨(c,x,y),false,f⟩

def row (c : Role) (x : Fin b) (f : Trio b → Bool) : Check b :=
  (List.finRange b).map (fun y => [tip c x y f])

theorem row_keys (f : Trio b → Bool) :
    keys (row c x f) = (List.finRange b).map (fun y => (c,x,y)) := by
  rw [row,keys,List.flatMap_map]
  exact List.map_eq_flatMap.symm

theorem row_clean (part : M.Perm (List.finRange b)) (f : Trio b → Bool) :
    Clean M (row c x f) := by
  constructor
  · rw [row,List.length_map,part.length_eq];exact Nat.le_refl _
  · intro z hz
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz;simp
  · rw [row_keys]
    exact nodup_key (List.nodup_finRange _) (fun _ _ _ _ h =>
      congrArg (fun p : EdgeRef b => p.2.2) h)
  · rw [row_keys]
    intro z hz
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
    apply board_mem.mpr
    exact ⟨part.symm.subset (by simp),part.symm.subset (by simp)⟩

theorem measured_row (f : Trio b → Bool) :
    recorded D (row c x f) =
      total (List.finRange b) (fun y => indicator ((tip c x y f).read D)) := by
  simp only [recorded,row,total,List.map_map,Function.comp_def,List.map_cons,
    List.map_nil,List.prod_cons,List.prod_nil,Rat.mul_one]

theorem predicted_row (f : Trio b → Bool) (B : Book b) :
    predicted B (row c x f) =
      total (List.finRange b) (fun y => total B.M (fun z =>
        B.pay (rotate c x y z)*indicator (f (rotate c x y z)))) := by
  have first : predicted B (row c x f) =
      total (List.finRange b) (fun y => (tip c x y f).forecast B) := by
    simp only [predicted,row,total,List.map_map,Function.comp_def,List.map_cons,
      List.map_nil,List.prod_cons,List.prod_nil,Rat.mul_one]
  rw [first]
  refine total_eq fun y _ => ?_
  change 0 + total B.M (fun z => B.pay (rotate c x y z)*
    (indicator (f (rotate c x y z))-0)) = _
  rw [Rat.zero_add]
  refine total_eq fun z _ => ?_
  rw [sub_nil]

def rootFlag (c : Role) (x : Fin b) (f : Trio b → Bool) (d : Trio b) :=
  (Round.corner d c == x) && f d

def onWire (e : EdgeRef b) (f : Trio b → Bool) (d : Trio b) :=
  decide (e ∈ refs d) && f d

end BHPT.PathCase.Engine.Measure
