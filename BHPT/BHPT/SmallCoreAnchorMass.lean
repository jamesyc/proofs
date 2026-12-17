module
public import BHPT.SmallCoreGiantLeaves

@[expose] public section

/-! Exact contact mass for the actual ordinary slots and their
protected subfamily. Distinct forest vertices are counted once in
each incidence row. -/
namespace BHPT.SmallCore

theorem mass_filter_count (A : List α) (B : List β) (rel : α→β→Bool) :
    mass A (fun x => (B.filter (rel x)).length) =
      mass B (fun y => (A.filter (fun x => rel x y)).length) := by
  induction A with
  | nil =>
    change (0:Nat) = mass B (fun _ => 0)
    simp [mass_const]
  | cons x A ih =>
    have step : (fun y => ((x::A).filter (fun a => rel a y)).length) =
        fun y => (if rel x y then 1 else 0)+(A.filter (fun a => rel a y)).length := by
      funext y
      cases h : rel x y
      · simp [h]
      · simp [h,Nat.add_comm]
    change (B.filter (rel x)).length + mass A (fun x => (B.filter (rel x)).length) = _
    rw [step,mass_add,ih]
    have one : mass B (fun y => if rel x y then 1 else 0)=(B.filter (rel x)).length := by
      unfold mass
      rw [← DegreeLedger.sum_filter_as_weight B (rel x) (fun _ => 1)]
      exact (mass_const _ 1).trans (Nat.one_mul _)
    rw [one]

theorem adjacent_label_count (G : Graph v) (x : Fin v) (L : List (Fin v))
    (nd : L.Nodup) (each : ∀ y∈L, G.Adj x y) : L.length≤G.degree x := by
  have sub : L⊆(spokes G x).map (other x) := by
    intro y hy
    have h := each y hy
    have ne := G.adj_ne h
    let e := Edge.ofDistinct x y ne
    refine List.mem_map.mpr ⟨e,(mem_spokes G x e).mpr
      ⟨Graph.mem_edge_of_adj ne h,ofDistinct_incident ne⟩,other_ofDistinct ne⟩
  have le := nd.length_le_of_subset sub
  rw [List.length_map] at le
  exact le

noncomputable def contactCount (T : Tree) (labels : List (Fin T.order)) (x : Fin T.order) :
    Nat := by
  classical
  exact (labels.filter (fun y => decide (T.graph.Adj x y))).length

/-- Any duplicate-free endpoint roster extracted from the original
induced slot matching pays at most 2D times the number of slots, over
all actual forest contact rows. -/
theorem endpoint_contact_mass (T : Tree) (D : Nat) {L : List (Edge T.order)}
    (slots : InducedSlots T D L) (endpoints forest : List (Fin T.order))
    (en : endpoints.Nodup) (fn' : forest.Nodup)
    (inside : ∀ u∈endpoints, ∃ e∈L, endpoint e u) :
    mass forest (contactCount T endpoints) ≤ 2*D*L.length := by
  classical
  let rel (x y : Fin T.order) : Bool := decide (T.graph.Adj x y)
  have flip : mass forest (contactCount T endpoints) =
      mass endpoints (fun y => (forest.filter (fun x => rel x y)).length) :=
    mass_filter_count forest endpoints rel
  rw [flip]
  have rows (y : Fin T.order) (hy : y∈endpoints) :
      (forest.filter (fun x => rel x y)).length≤D := by
    have l := adjacent_label_count T.graph y (forest.filter (fun x => rel x y))
      (fn'.filter _) (fun x hx => T.graph.adj_symm (of_decide_eq_true (List.mem_filter.mp hx).2))
    obtain ⟨e,he,rfl | rfl⟩ := inside y hy
    · exact Nat.le_trans l (slot_edges_orig T slots he).2.1
    · exact Nat.le_trans l (slot_edges_orig T slots he).2.2
  have h := DegreeLedger.sum_map_le endpoints _ _ rows
  change mass endpoints (fun y => (forest.filter (fun x => rel x y)).length) ≤
    mass endpoints (fun _ => D) at h
  rw [mass_const] at h
  have sub : endpoints⊆L.map Edge.low++L.map Edge.high := by
    intro x hx
    obtain ⟨e,he,rfl | rfl⟩ := inside x hx
    · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨e,he,rfl⟩))
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨e,he,rfl⟩))
  have len := en.length_le_of_subset sub
  rw [List.length_append,List.length_map,List.length_map] at len
  have tail := Nat.mul_le_mul_left D len
  have equiv : D*(L.length+L.length)=2*D*L.length := by
    rw [Nat.mul_add,Nat.mul_assoc,Nat.two_mul]
  rw [equiv] at tail
  exact Nat.le_trans h tail

noncomputable def protectedRoster (T : Tree) (L : List (Edge T.order)) (root : Fin T.order) :
    List (Fin T.order) := by
  classical
  exact (List.finRange T.order).filter (fun u => decide (ProtectedEndpoint T L root u))

/-- For the protected incidence tests, the summed width and individual
cap describe the same actual contact lists as protectedContacts_le_one. -/
theorem protected_contact_mass (T : Tree) (D : Nat) {L : List (Edge T.order)}
    (slots : InducedSlots T D L) (root : Fin T.order)
    (forest : List (Fin T.order)) (nd : forest.Nodup) :
    mass forest (fun x => (protectedContacts T L root x).length) ≤ 2*D*L.length := by
  classical
  let P := protectedRoster T L root
  have cards : (fun x => (protectedContacts T L root x).length) = contactCount T P := by
    funext x
    unfold protectedContacts contactCount P protectedRoster
    rw [List.filter_filter]
    apply congrArg List.length
    apply List.filter_congr
    intro y _
    simp [Bool.and_comm]
  rw [cards]
  apply endpoint_contact_mass T D slots P forest ((List.nodup_finRange _).filter _) nd
  intro u hu
  have actual : ProtectedEndpoint T L root u := of_decide_eq_true (List.mem_filter.mp hu).2
  obtain ⟨e,he,h,_⟩ := actual
  exact ⟨e,he,h⟩

end BHPT.SmallCore
