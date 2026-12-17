module
public import BHPT.PathChestBridgeTrim

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Linear
variable {b k n u a : Nat} {p w r : Rat} {L K : List (Fin b)} {M : Fin b → Fin b → Bool}
  

/-- A full copy list with no virtual arcs and no multiplicity. -/
structure Tablet (M : Fin b → Fin b → Bool) (L K : List (Fin b)) (n : Nat) where
  row : Fin n → Fin b
  col : Fin n → Fin b
  rows : (List.finRange n).map row = L
  cols : (List.finRange n).map col = K
  uniqueL : L.Nodup
  uniqueK : K.Nodup

namespace Tablet
variable (B : Tablet M L K n)

def edges := Rect.links (fun x y => M (B.row x) (B.col y)) (List.finRange n) (List.finRange n)

theorem distinct : B.edges.Nodup := Rect.nodup _ (List.nodup_finRange _) (List.nodup_finRange _)

def graph : SmallCore.BipartiteCopies n n B.edges.length where
  left e := (B.edges.get e).1
  right e := (B.edges.get e).2

def entry (e : Fin B.edges.length) := (B.row (B.graph.left e), B.col (B.graph.right e))

theorem legal (e : Fin B.edges.length) :
    M (B.entry e).1 (B.entry e).2 = true :=
  (Rect.mem_links.mp (List.get_mem B.edges e)).2.2

theorem row_nd : ((List.finRange n).map B.row).Nodup := B.rows.symm ▸ B.uniqueL
theorem col_nd : ((List.finRange n).map B.col).Nodup := B.cols.symm ▸ B.uniqueK

theorem unique {e f : Fin B.edges.length} (h : B.entry e = B.entry f) : e = f := by
  have eq : B.edges.get e = B.edges.get f := Prod.ext
    (indexed_injective B.row_nd (congrArg Prod.fst h))
    (indexed_injective B.col_nd (congrArg Prod.snd h))
  exact Fin.ext (B.distinct.getElem_inj.mp eq)

theorem rectangle_le (X Y : List (Fin n)) (xn : X.Nodup) :
    (Rect.links M (X.map B.row)
      (((List.finRange n).filter fun i => decide (i ∉ Y)).map B.col)).length ≤
      (B.graph.crossing X Y).length := by
  let Z := (List.finRange n).filter fun i => decide (i ∉ Y)
  have xnd := indexed_sub B.row_nd xn
  have ynd := indexed_sub B.col_nd (show Z.Nodup from (List.nodup_finRange _).filter _)
  have sub : Rect.links M (X.map B.row) (Z.map B.col) ⊆
      (B.graph.crossing X Y).map B.entry := by
    intro r hr
    obtain ⟨hl,hy,ok⟩ := Rect.mem_links.mp hr
    obtain ⟨i,hi,ei⟩ := List.mem_map.mp hl
    obtain ⟨k,hk,ek⟩ := List.mem_map.mp hy
    have good : (i,k) ∈ B.edges := Rect.mem_links.mpr
      ⟨List.mem_finRange _,List.mem_finRange _,by change M (B.row i) (B.col k) = true;rw [ei,ek];exact ok⟩
    obtain ⟨e,he⟩ := List.mem_iff_get.mp good
    have a : B.graph.left e = i := congrArg Prod.fst he
    have d : B.graph.right e = k := congrArg Prod.snd he
    have kh := of_decide_eq_true (List.mem_filter.mp hk).2
    exact List.mem_map.mpr ⟨e,List.mem_filter.mpr
      ⟨List.mem_finRange _,decide_eq_true ⟨a ▸ hi,d ▸ kh⟩⟩,
      Prod.ext ((congrArg B.row a).trans ei) ((congrArg B.col d).trans ek)⟩
  have h := (Rect.nodup _ xnd ynd).length_le_of_subset sub
  rw [List.length_map] at h
  exact h

theorem room (h : roomFor M L K a) (X Y : List (Fin n)) (xn : X.Nodup) (yn : Y.Nodup) :
    a * (X.length - Y.length) ≤ (B.graph.crossing X Y).length := by
  by_cases ord : Y.length < X.length
  · let Z := (List.finRange n).filter fun i => decide (i ∉ Y)
    have xnd := indexed_sub B.row_nd xn
    have ynd := indexed_sub B.col_nd (show Z.Nodup from (List.nodup_finRange _).filter _)
    have sx : X.map B.row ⊆ L := by
      conv => rhs; rw [←B.rows]
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
    have sy : Z.map B.col ⊆ K := by
      conv => rhs; rw [←B.cols]
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
    have ly : Z.length = n-Y.length := complement_length _ yn
    have ny : Y.length ≤ n := by
      have hsub : Y ⊆ List.finRange n := fun _ _ => List.mem_finRange _
      simpa using yn.length_le_of_subset hsub
    have ln : L.length = n := by rw [←B.rows];simp
    have k := h _ _ xnd ynd sx sy (X.length-Y.length)
      (by rw [List.length_map,List.length_map,ly,ln];omega) (by omega)
    exact Nat.le_trans k (B.rectangle_le X Y xn)
  · simp [Nat.sub_eq_zero_of_le (by omega : X.length ≤ Y.length)]

end Tablet

end BHPT.PathCase.Engine.Clear
