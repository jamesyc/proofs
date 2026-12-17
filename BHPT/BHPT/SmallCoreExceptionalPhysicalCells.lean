module
public import BHPT.SmallCoreExceptionalHeavyOriginal
public import BHPT.SmallCoreExceptionalSelectedRoute

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected

def physicalCell (x : Fin m) : Fin 3 := ⟨x.val%3,by omega⟩

def cellSize (m : Nat) (c : Fin 3) : Nat := if c.val<m%3 then m/3+1 else m/3

def cellSite (c : Fin 3) (i : Fin (cellSize m c)) : Fin m :=
  ⟨3*i.val+c.val,by
    have p := i.isLt
    have t := c.isLt
    unfold cellSize at p
    split at p <;> omega⟩

theorem cellSite_label (c : Fin 3) (i : Fin (cellSize m c)) :
    physicalCell (cellSite c i)=c := by
  apply Fin.ext
  change (3*i.val+c.val)%3=c.val
  have t := c.isLt
  omega

theorem cellSite_inj {c : Fin 3} {i j : Fin (cellSize m c)} (e : cellSite c i=cellSite c j) : i=j := by
  have q := congrArg Fin.val e
  change 3*i.val+c.val=3*j.val+c.val at q
  exact Fin.ext (by omega)

theorem cellSite_surj (x : Fin m) : ∃ i,cellSite (physicalCell x) i=x := by
  let c := physicalCell x
  have eq : c.val=x.val%3 := rfl
  have xr := x.isLt
  have i : x.val/3<cellSize m c := by
    unfold cellSize
    split <;> omega
  let j : Fin (cellSize m c) := ⟨x.val/3,i⟩
  exact ⟨j,Fin.ext (by change 3*(x.val/3)+c.val=x.val;omega)⟩

def cellRoster (m : Nat) (c : Fin 3) : List (Fin m) :=
  (List.finRange (cellSize m c)).map (cellSite c)

theorem mem_cellRoster {c : Fin 3} {x : Fin m} :
    x∈cellRoster m c ↔ physicalCell x=c := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact cellSite_label c i
  · intro h
    obtain ⟨i,e⟩ := cellSite_surj x
    subst c
    exact List.mem_map.mpr ⟨i,List.mem_finRange _,e⟩

theorem cellRoster_verified (m : Nat) (c : Fin 3) :
    (cellRoster m c).Nodup ∧ m/3≤(cellRoster m c).length ∧ (cellRoster m c).length≤m/3+1 := by
  have fit : (cellRoster m c).length=cellSize m c := by simp [cellRoster]
  refine ⟨(List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun h e=>h (cellSite_inj e)))),?_,?_⟩
  all_goals rw [fit,cellSize];split <;> omega

theorem cellRoster_apart (m : Nat) (i j : Fin 3) (ne : i≠j) :
    ∀ x∈cellRoster m i,x∉cellRoster m j :=
  fun _ hi hj => ne ((mem_cellRoster.mp hi).symm.trans (mem_cellRoster.mp hj))

end BHPT.SmallCore.ExceptionalSelected
