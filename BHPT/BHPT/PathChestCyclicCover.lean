module
public import BHPT.PathChestRoles

@[expose] public section

/-! Translate integral decompositions in the directed role language
back to the exact physical stocks. No quotient by interchanging
paired labels is used in this conversion. -/
namespace BHPT.PathCase.Engine
open Orientation

variable {b j : Nat} {C : Chest b j} {A : Direction b} {E : ArcStock b}

def orderThree (t : Triangle b) : ArcStock b :=
  [inRole .x t.arc,inRole .y t.yz,inRole .z t.zx]

theorem normalized (f : Face (Site b)) (p : Valid f.blocks) :
    ∃ t : Triangle b, (orderThree t).Perm f.blocks := by
  rcases f with ⟨⟨d,x⟩,⟨d',y⟩,⟨d'',z⟩⟩
  have a : d.next = d' ∧ x ≠ y := p ((d,x),(d',y)) (by simp [Face.blocks])
  have c : d'.next = d'' ∧ y ≠ z := p ((d',y),(d'',z)) (by simp [Face.blocks])
  have e : d''.next = d ∧ z ≠ x := p ((d'',z),(d,x)) (by simp [Face.blocks])
  rcases a with ⟨rfl,xy⟩
  rcases c with ⟨rfl,yz⟩
  have zx := e.2
  cases d with
  | x => exact ⟨⟨x,y,z,xy,zx,yz.symm⟩,.refl _⟩
  | y =>
    refine ⟨⟨z,x,y,zx,yz,xy.symm⟩,?_⟩
    exact (List.perm_append_singleton ((Role.x,z),(Role.y,x))
      [((Role.y,x),(Role.z,y)),((Role.z,y),(Role.x,z))]).symm
  | z =>
    refine ⟨⟨y,z,x,yz,xy,zx.symm⟩,?_⟩
    exact List.perm_append_singleton ((Role.z,x),(Role.x,y))
      [((Role.x,y),(Role.y,z)),((Role.y,z),(Role.z,x))]

theorem indexed (tile : Tiled E) (p : Valid E) :
    ∃ L : List (Triangle b), (L.flatMap orderThree).Perm E := by
  obtain ⟨F,m⟩ := tile
  have h : Valid (F.flatMap Face.blocks) := fun e he => p _ (m.mem_iff.mp he)
  suffices ∃ L : List (Triangle b), (L.flatMap orderThree).Perm (F.flatMap Face.blocks) by
    obtain ⟨L,eq⟩ := this
    exact ⟨L,eq.trans m⟩
  clear p m
  induction F with
  | nil => exact ⟨[],.refl _⟩
  | cons f F ih =>
    rw [List.flatMap_cons] at h ⊢
    obtain ⟨t,pt⟩ := normalized f (fun _ he => h _ (List.mem_append.mpr (.inl he)))
    obtain ⟨L,pL⟩ := ih (fun _ he => h _ (List.mem_append.mpr (.inr he)))
    exact ⟨t::L, by rw [List.flatMap_cons];exact pt.append pL⟩

def pick (c : Role) (e : Dart (Site b)) : Option (Arc b) :=
  if e.1.1 = c then some (e.1.2,e.2.2) else none

theorem same_role (d c : Role) (L : List (Arc b)) :
    (L.map (inRole d)).filterMap (pick c) = if d = c then L else [] := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons,List.filterMap_cons,ih]
    by_cases e : d = c <;> simp [pick,inRole,e]

def directionAt (t : Triangle b) : Role → Arc b
  | .x => t.arc
  | .y => t.yz
  | .z => t.zx

theorem role_entries (L : List (Triangle b)) (c : Role) :
    (L.flatMap orderThree).filterMap (pick c) = L.map (fun t => directionAt t c) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons,List.filterMap_append,ih,List.map_cons]
    cases c <;> rfl

theorem entries_recover (p : C.Frame A) (tile : Tiled (full C A)) :
    ∃ L : List (Triangle b), C.Cycles A L := by
  obtain ⟨L,q⟩ := indexed tile (valid_full p)
  have h (c : Role) := q.filterMap (pick c)
  have x := h .x
  have y := h .y
  have z := h .z
  simp only [role_entries, full, List.filterMap_append, same_role] at x y z
  refine ⟨L,?_,?_,?_⟩
  · simpa [directionAt] using x
  · simpa [directionAt] using y
  · simpa [directionAt] using z

theorem physical_recover (p : C.Frame A) (tile : Tiled (full C A)) :
    ∃ L : List (Triangle b), C.Physical L := by
  obtain ⟨L,h⟩ := entries_recover p tile
  exact ⟨L,p.physical h⟩

end BHPT.PathCase.Engine
