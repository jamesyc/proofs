module
public import BHPT.PathCOddSweep

@[expose] public section

/-! A special-anchored crop may meet the odd host at either endpoint.
An exact fixed-edge incidence lemma avoids separate routing proofs for
the two orientations. -/
namespace BHPT.PathCase.CPrecharge.FixedMenu
open BHPT.SmallCore
variable {v k : Nat}

/-- Named fixed neighbours reserve the literal physical edge, in either
orientation, rather than a fresh graph edge with the same endpoints. -/
theorem advertised (M : FixedMenu v k) (i : Fin k)
    (l : i.castSucc∈M.fixed) (r : i.succ∈M.fixed)
    {x y : Fin v} (lx : M.names i.castSucc=x) (ry : M.names i.succ=y) (ne : x≠y) :
    Edge.ofDistinct x y ne∈M.heldEdges := by
  let z : {i // i ∈ M.fixedEdges} := ⟨i,(M.fixedEdges_mem i).mpr ⟨l,r⟩⟩
  apply List.mem_map.mpr
  refine ⟨z,List.mem_attach _ _,?_⟩
  apply Subtype.ext
  unfold edgeName Edge.ofDistinct
  simp only [z,lx,ry]

/-- The reflected anchored menu preserves the original crop orientation:
the old left pin stays at 0 even when the odd host is the right pin. -/
def oddEnd (k : Nat) (h : 2≤k) (a y o : Fin v) (nd : [a,y,o].Nodup) :
    FixedMenu v k :=
  ofPairs a [(0,a),(⟨k-1,by omega⟩,y),(Fin.last k,o)] (by
    let q : Fin (k+1) := ⟨k-1,by omega⟩
    change ([0,q,Fin.last k]:List (Fin (k+1))).Nodup
    have a : (0:Fin (k+1))≠q := fun g => by
      have e := congrArg Fin.val g
      change 0=k-1 at e
      omega
    have b : (0:Fin (k+1))≠Fin.last k := fun g => by
      have e := congrArg Fin.val g
      change 0=k at e
      omega
    have c : q≠Fin.last k := fun g => by
      have e := congrArg Fin.val g
      change k-1=k at e
      omega
    simp [a,b,c]) nd

theorem oddEnd_pair (k : Nat) (h : 2≤k) (a y o : Fin v) (nd : [a,y,o].Nodup)
    (ne : o≠y) : Edge.ofDistinct o y ne∈(oddEnd k h a y o nd).heldEdges := by
  let i : Fin k := ⟨k-1,by omega⟩
  have es : i.succ=Fin.last k := Fin.ext (by change k-1+1=k; omega)
  have hx : (i.castSucc,y) ∈
      ([(0,a),(⟨k-1,by omega⟩,y),(Fin.last k,o)] : List (Fin (k+1)×Fin v)) := by
    simp [i,Fin.castSucc]
  have ho : (i.succ,o) ∈
      ([(0,a),(⟨k-1,by omega⟩,y),(Fin.last k,o)] : List (Fin (k+1)×Fin v)) := by
    simp [es]
  have l : i.castSucc∈(oddEnd k h a y o nd).fixed := List.mem_map.mpr ⟨_,hx,rfl⟩
  have r : i.succ∈(oddEnd k h a y o nd).fixed := List.mem_map.mpr ⟨_,ho,rfl⟩
  rw [Run.edge_ofDistinct_comm ne]
  exact advertised _ i l r (ofPairs_name _ _ _ _ _ _ hx) (ofPairs_name _ _ _ _ _ _ ho) ne.symm

theorem oddStart_pair (k : Nat) (h : 2≤k) (o y z : Fin v) (nd : [o,y,z].Nodup)
    (ne : o≠y) : Edge.ofDistinct o y ne∈(oddStart k h o y z nd).heldEdges := by
  let i : Fin k := ⟨0,by omega⟩
  have ho : (i.castSucc,o) ∈
      ([(0,o),(⟨1,by omega⟩,y),(Fin.last k,z)] : List (Fin (k+1)×Fin v)) := by
    simp [i,Fin.castSucc]
  have hy : (i.succ,y) ∈
      ([(0,o),(⟨1,by omega⟩,y),(Fin.last k,z)] : List (Fin (k+1)×Fin v)) := by
    simp [i,Fin.succ]
  have l : i.castSucc∈(oddStart k h o y z nd).fixed := List.mem_map.mpr ⟨_,ho,rfl⟩
  have r : i.succ∈(oddStart k h o y z nd).fixed := List.mem_map.mpr ⟨_,hy,rfl⟩
  exact advertised _ i l r (ofPairs_name _ _ _ _ _ _ ho) (ofPairs_name _ _ _ _ _ _ hy) ne

theorem oddPass_pair (k mid : Nat) (lo : 3≤mid) (hi : mid+3≤k)
    (a x o y z : Fin v) (nd : [a,x,o,y,z].Nodup) (nx : o≠x) (ny : o≠y) :
    Edge.ofDistinct o x nx∈(oddPass k mid lo hi a x o y z nd).heldEdges ∧
    Edge.ofDistinct o y ny∈(oddPass k mid lo hi a x o y z nd).heldEdges := by
  let i : Fin k := ⟨mid-1,by omega⟩
  let j : Fin k := ⟨mid,by omega⟩
  have ij : i.succ=j.castSucc := Fin.ext (by change mid-1+1=mid; omega)
  let W : List (Fin (k+1)×Fin v) :=
    [(0,a),(⟨mid-1,by omega⟩,x),(⟨mid,by omega⟩,o),
      (⟨mid+1,by omega⟩,y),(Fin.last k,z)]
  have hx : (i.castSucc,x) ∈ W := by simp [W,i,Fin.castSucc]
  have ho : (j.castSucc,o) ∈ W := by simp [W,j,Fin.castSucc]
  have hy : (j.succ,y) ∈ W := by simp [W,j,Fin.succ]
  have ho' : (i.succ,o) ∈ W := ij.symm ▸ ho
  constructor
  · rw [Run.edge_ofDistinct_comm nx]
    exact advertised _ i (List.mem_map.mpr ⟨_,hx,rfl⟩) (List.mem_map.mpr ⟨_,ho',rfl⟩)
      (ofPairs_name _ _ _ _ _ _ hx) (ofPairs_name _ _ _ _ _ _ ho') nx.symm
  · exact advertised _ j (List.mem_map.mpr ⟨_,ho,rfl⟩) (List.mem_map.mpr ⟨_,hy,rfl⟩)
      (ofPairs_name _ _ _ _ _ _ ho) (ofPairs_name _ _ _ _ _ _ hy) ny

end BHPT.PathCase.CPrecharge.FixedMenu
