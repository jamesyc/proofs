module
public import BHPT.Degrees
public import BHPT.CoreCover

@[expose] public section

namespace BHPT

namespace Edge

theorem distinct_from_one_endpoint {x y z : Fin v} (xy : x ≠ y) (xz : x ≠ z)
    (yz : y ≠ z) : ofDistinct x y xy ≠ ofDistinct x z xz := by
  intro h
  by_cases a : x.val < y.val <;> by_cases b : x.val < z.val
  · exact yz (by simpa only [ofDistinct, dite_eq_left a, dite_eq_left b, high] using (congrArg (fun e : Edge v => e.high) h))
  · exact xy.symm (by simpa only [ofDistinct, dite_eq_left a, dite_eq_right b, high] using (congrArg (fun e : Edge v => e.high) h))
  · exact xz (by simpa only [ofDistinct, dite_eq_right a, dite_eq_left b, high] using (congrArg (fun e : Edge v => e.high) h))
  · exact yz (by simpa only [ofDistinct, dite_eq_right a, dite_eq_right b, low] using (congrArg (fun e : Edge v => e.low) h))

end Edge

namespace Graph

variable {v : Nat} {G : Graph v}

theorem adj_ne (h : G.Adj x y) : x ≠ y :=
  fun eq => G.adj_irrefl x (eq ▸ h)

private theorem incident_ofDistinct_left {x y : Fin v} (h : x ≠ y) :
    incident x (Edge.ofDistinct x y h) = true := by
  unfold Edge.ofDistinct
  split <;> simp [incident, Edge.low, Edge.high]

theorem degree_three_of_distinct_neighbors (G : Graph v) {x y z t : Fin v}
    (a : G.Adj x y) (b : G.Adj x z) (c : G.Adj x t)
    (yz : y ≠ z) (yt : y ≠ t) (zt : z ≠ t) : 3 ≤ G.degree x := by
  let ey := Edge.ofDistinct x y (adj_ne a)
  let ez := Edge.ofDistinct x z (adj_ne b)
  let et := Edge.ofDistinct x t (adj_ne c)
  have hyz : ey ≠ ez := Edge.distinct_from_one_endpoint _ _ yz
  have hyt : ey ≠ et := Edge.distinct_from_one_endpoint _ _ yt
  have hzt : ez ≠ et := Edge.distinct_from_one_endpoint _ _ zt
  have hn : [ey,ez,et].Nodup := by simp [hyz,hyt,hzt]
  change 3 ≤ (G.edges.filter (incident x)).length
  apply List.Nodup.length_le_of_subset hn
  intro e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with h | h | h
  · exact h.symm ▸ List.mem_filter.mpr ⟨mem_edge_of_adj _ a, incident_ofDistinct_left _⟩
  · exact h.symm ▸ List.mem_filter.mpr ⟨mem_edge_of_adj _ b, incident_ofDistinct_left _⟩
  · exact h.symm ▸ List.mem_filter.mpr ⟨mem_edge_of_adj _ c, incident_ofDistinct_left _⟩

theorem adjacentAlong_of_walk (G : Graph v) {x : Fin v} {A : List (Fin v)}
    (w : G.walk x A) : G.AdjacentAlong (x::A) := by
  induction A generalizing x with
  | nil =>
    intro i hi
    simp at hi
  | cons y A ih =>
    intro i hi
    cases i with
    | zero => exact w.1
    | succ i =>
      have hh : i+1 < (y::A).length := by simp only [List.length_cons] at hi ⊢; omega
      exact ih w.2 i hh

theorem inside_of_induced_walk (G : Graph v) (L : List (Fin v))
    {x : Fin v} {A : List (Fin v)} (hx : x ∈ L) (w : (G.induce L).walk x A) :
    ∀ z ∈ x::A, z ∈ L := by
  induction A generalizing x with
  | nil => simpa using hx
  | cons y A ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx
    · exact ih ((G.adj_induce L).mp w.1).2.2 w.2 z hz

namespace Path

variable {x y z : Fin v}

def prepend (p : G.Path x y) (h : G.Adj z x) (fresh : z ∉ x::p.tail) : G.Path z y :=
  ⟨x::p.tail,⟨h,p.isWalk⟩, by simpa only [List.getLast?_cons_cons] using p.endpoint,
     List.nodup_cons.mpr ⟨fresh,p.distinct⟩⟩

theorem take_to (p : G.Path x y) {z : Fin v} (h : z ∈ x::p.tail) :
    Nonempty (G.Path x z) := by
  rcases List.mem_cons.mp h with rfl | hz
  · exact ⟨Path.nil _⟩
  · obtain ⟨A,B,e⟩ := List.append_of_mem hz
    have eq : p.tail = (A++[z])++B := by simpa using e
    have endpoint : (x :: (A ++ [z])).getLast? = some z := by
      change ((x::A)++[z]).getLast? = some z
      rw [List.getLast?_append]
      rfl
    exact ⟨p.initial (A++[z]) B eq endpoint⟩

end Path

end Graph
end BHPT
