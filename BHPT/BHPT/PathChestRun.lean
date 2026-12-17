module
public import BHPT.PathCaseCrop
public import BHPT.PathCaseActive
public import BHPT.PathChestTriangles

@[expose] public section

/-! One diamond gives a literal length-three walk on the FULL graph
between the two prescribed terminal images, without the odd site.
Undirected canonicalization happens only at the edge level. -/

namespace BHPT.PathCase

theorem edge_flip {v : Nat} {x y : Fin v} (h : x ≠ y) :
    Edge.ofDistinct y x (Ne.symm h) = Edge.ofDistinct x y h := by
  have h' : x.val ≠ y.val := fun e => h (Fin.ext e)
  unfold Edge.ofDistinct
  split <;> split
  · omega
  · rfl
  · rfl
  · omega

theorem embedded_pair {a b : Nat} (f : Edge.Embedding a b) {x y : Fin a} (h : x ≠ y) :
    Edge.map f (Edge.ofDistinct x y h) =
      Edge.ofDistinct (f.toFun x) (f.toFun y) (fun e => h (f.injective e)) := by
  unfold Edge.map
  by_cases e : x.val < y.val
  · simp only [Edge.ofDistinct,dite_eq_left e,Edge.low,Edge.high]
  · rw [←edge_flip (fun t => h (f.injective t))]
    simp only [Edge.ofDistinct,dite_eq_right e,Edge.low,Edge.high]

theorem mapped_adj {v : Nat} {G : Graph v} {x y : Fin v} {h : x ≠ y}
    (p : Edge.ofDistinct x y h ∈ G.edges) : G.Adj x y := by
  refine ⟨_,p,?_⟩
  unfold Edge.ofDistinct
  split <;> simp [Edge.low,Edge.high]

namespace Diamond
variable {n j : Nat} {L : SideLayout n} {F : FStock L j}
  {D : List (Diamond n j)}

def trace (L : SideLayout n) (d : Diamond n j) (p : Fin 4) : Fin (hostOrder n) :=
  if p.val = 0 then L.left.toFun d.z else
  if p.val = 1 then L.left.toFun d.x else
  if p.val = 2 then L.right.toFun d.y else L.right.toFun d.z

theorem trace_injective (L : SideLayout n) (d : Diamond n j) {p q : Fin 4}
    (e : d.trace L p = d.trace L q) : p = q := by
  have l : L.left.toFun d.z ≠ L.left.toFun d.x := fun eq => d.z_ne_x (L.left.injective eq)
  have r : L.right.toFun d.z ≠ L.right.toFun d.y := fun eq => d.z_ne_y (L.right.injective eq)
  have a := L.separate d.z d.z
  have b := L.separate d.z d.y
  have c := L.separate d.x d.z
  have g := L.separate d.x d.y
  unfold trace at e
  split at e <;> split at e <;> grind

theorem trace_minus (P : F.chest.Uses D) {d : Diamond n j} (hd : d ∈ D) :
    Edge.map L.left d.minusEdge ∈ F.residual.edges := by
  have m : d.minusEdge ∈ F.minus.edges :=
    P.minus.subset (List.mem_map.mpr ⟨d,hd,rfl⟩)
  exact F.blocks.subset (List.mem_append_left _
    (List.mem_append_left _ (List.mem_map.mpr ⟨_,m,rfl⟩)))

theorem trace_plus (P : F.chest.Uses D) {d : Diamond n j} (hd : d ∈ D) :
    Edge.map L.right d.plusEdge ∈ F.residual.edges := by
  have m : d.plusEdge ∈ F.plus.edges :=
    P.plus.subset (List.mem_map.mpr ⟨d,hd,rfl⟩)
  exact F.blocks.subset (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩)))

theorem trace_cross (P : F.chest.Uses D) {d : Diamond n j} (hd : d ∈ D) :
    L.arc d.arc ∈ F.residual.edges := by
  have m : d.arc ∈ F.cross :=
    P.cross.subset (List.mem_map.mpr ⟨d,hd,rfl⟩)
  exact F.blocks.subset (List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩))

def run (P : F.chest.Uses D) (d : Diamond n j) (hd : d ∈ D) : Run F.residual 3 where
  site := d.trace L
  inj := trace_injective L d
  walk a := by
    have cases3 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases cases3 with rfl | rfl | rfl
    · have h := trace_minus P hd
      rw [minusEdge,embedded_pair] at h
      exact mapped_adj h
    · exact mapped_adj (trace_cross P hd)
    · have h := trace_plus P hd
      rw [plusEdge,embedded_pair,←edge_flip] at h
      exact mapped_adj h

theorem run_edges (P : F.chest.Uses D) {d : Diamond n j} (hd : d ∈ D) :
    (d.run P hd).edges =
      [Edge.map L.left d.minusEdge,L.arc d.arc,Edge.map L.right d.plusEdge] := by
  rw [minusEdge,plusEdge,embedded_pair,embedded_pair,←edge_flip
    (fun e => d.z_ne_y (L.right.injective e))]
  rfl

theorem run_inside (P : F.chest.Uses D) {d : Diamond n j} (hd : d ∈ D)
    (x : Fin (hostOrder n)) :
    (d.run P hd).interior x ↔ x = L.left.toFun d.x ∨ x = L.right.toFun d.y := by
  constructor
  · rintro ⟨a,lo,hi,rfl⟩
    change Fin 4 at a
    rcases (show a = 1 ∨ a = 2 by omega) with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨1,by decide,by decide,rfl⟩
    · exact ⟨2,by decide,by decide,rfl⟩

theorem run_free (P : F.chest.Uses D) {d : Diamond n j} (hd : d ∈ D)
    {x : Fin (hostOrder n)} (hx : (d.run P hd).interior x) :
    x ∉ F.forbidden d.s ∧ x ≠ L.special := by
  rcases (run_inside P hd _).mp hx with rfl|rfl
  · exact ⟨(F.chest_left_free _ _).mp (P.minusFresh d hd), L.left_active _⟩
  · exact ⟨(F.chest_right_free _ _).mp (P.plusFresh d hd), L.right_active _⟩

end Diamond
end BHPT.PathCase
