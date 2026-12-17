module
public import BHPT.PathCaseStock
public import BHPT.LeafPacking

@[expose] public section

/-! Reattach genuine cropped paths to the same original guest vertices.
No virtual isolates, re-pairing, or injectivity on unplaced positions
is needed. Real parity leaves are part of the exterior at this point. -/

namespace BHPT.PathCase

open BHPT.Binary

variable {m n : Nat} {F : Family m} {B : (i : Fin m) → BarePacking (F i)}
abbrev Plans (B : (i : Fin m) → BarePacking (F i)) :=
  (i : Fin m) → CropPlan (B i)

def exteriorOccurrences (C : Plans B) : List (Leaf.Occurrence F) :=
  (Leaf.occurrences F).filter fun e => decide (e.2 ∉ (C e.1).removed)

def exteriorName (image : (i : Fin m) → Fin (F i).order → Fin (hostOrder n))
    (e : Leaf.Occurrence F) : Fin (hostOrder n) × Fin (hostOrder n) :=
  Orientation.name (image e.1 e.2.low, image e.1 e.2.high)

structure Exterior (C : Plans B) (n : Nat) where
  image : (i : Fin m) → Fin (F i).order → Fin (hostOrder n)
  injective : ∀ i x y, ¬(C i).cutInterior x → ¬(C i).cutInterior y →
    image i x = image i y → x = y
  originalEdgesDistinct : ((exteriorOccurrences C).map (exteriorName image)).Nodup
  residual : Graph (hostOrder n)
  unused : ∀ e ∈ exteriorOccurrences C,
    exteriorName image e ∉ residual.edges.map Subtype.val

abbrev CropAddress (C : Plans B) := Sigma fun i : Fin m => Fin (C i).count

structure PaidCrops {C : Plans B} (A : Exterior C n) where
  runs : ∀ (i : Fin m) (a : Fin (C i).count),
    Run A.residual ((C i).kind a).length
  first : ∀ i a, (runs i a).site 0 = A.image i (((C i).request a).site 0)
  last : ∀ i a, (runs i a).site (Fin.last ((C i).kind a).length) =
    A.image i (((C i).request a).site (Fin.last ((C i).kind a).length))
  new_old : ∀ i a (t : Fin (((C i).kind a).length+1)) x,
    0 < t.val → t.val < ((C i).kind a).length → ¬(C i).cutInterior x →
    (runs i a).site t ≠ A.image i x
  new_new : ∀ i (a b : Fin (C i).count)
      (t : Fin (((C i).kind a).length+1)) (u : Fin (((C i).kind b).length+1)),
    a ≠ b → 0 < t.val → t.val < ((C i).kind a).length →
    0 < u.val → u.val < ((C i).kind b).length → (runs i a).site t ≠ (runs i b).site u
  separateEdges : ∀ (a b : CropAddress C), a ≠ b →
    ∀ (x : Fin ((C a.1).kind a.2).length) (y : Fin ((C b.1).kind b.2).length),
      (runs a.1 a.2).edge x ≠ (runs b.1 b.2).edge y

namespace PaidCrops

variable {C : Plans B} {A : Exterior C n} (P : PaidCrops A)

private noncomputable def interiorImage (P : PaidCrops A) (i : Fin m) (x : Fin (F i).order)
    (h : (C i).cutInterior x) : Fin (hostOrder n) :=
  (P.runs i (Classical.choose h)).site (Classical.choose (Classical.choose_spec h))

noncomputable def place (i : Fin m) (x : Fin (F i).order) : Fin (hostOrder n) := by
  classical
  exact if h : (C i).cutInterior x then P.interiorImage i x h else A.image i x

theorem place_old {i : Fin m} {x : Fin (F i).order} (h : ¬(C i).cutInterior x) :
    P.place i x = A.image i x := by
  unfold place
  rw [dite_eq_right h]

private theorem paid_position_same (i : Fin m) {a b : Fin (C i).count} (q : a=b)
    (t : Fin (((C i).kind a).length+1)) (u : Fin (((C i).kind b).length+1))
    (e : ((C i).request a).site t = ((C i).request b).site u) :
    (P.runs i a).site t = (P.runs i b).site u := by
  subst b
  exact congrArg (P.runs i a).site (((C i).request a).inj e)

theorem place_inside (i : Fin m) (a : Fin (C i).count)
    (t : Fin (((C i).kind a).length+1)) (h₀ : 0 < t.val)
    (hk : t.val < ((C i).kind a).length) :
    P.place i (((C i).request a).site t) = (P.runs i a).site t := by
  let x := ((C i).request a).site t
  change P.place i x = _
  have h : (C i).cutInterior x := ⟨a,t,h₀,hk,rfl⟩
  rw [place, dite_eq_left h]
  let b := Classical.choose h
  let u := Classical.choose (Classical.choose_spec h)
  have e : ((C i).request b).site u = x :=
    (Classical.choose_spec (Classical.choose_spec h)).2.2
  change (P.runs i b).site u = _
  by_cases q : b=a
  · exact P.paid_position_same i q u t e
  · exact False.elim ((C i).request_disjoint q u t e)

theorem place_at_request (i : Fin m) (a : Fin (C i).count)
    (t : Fin (((C i).kind a).length+1)) :
    P.place i (((C i).request a).site t) = (P.runs i a).site t := by
  by_cases z : t.val = 0
  · have e : t = 0 := Fin.ext z
    rw [e, P.place_old ((C i).keeps_endpoints a).1]
    exact (P.first i a).symm
  by_cases l : t.val = ((C i).kind a).length
  · have e : t = Fin.last ((C i).kind a).length := Fin.ext l
    rw [e, P.place_old ((C i).keeps_endpoints a).2]
    exact (P.last i a).symm
  have bound := t.isLt
  exact P.place_inside i a t (by omega) (by omega)

theorem place_inj (i : Fin m) {x y : Fin (F i).order} (eq : P.place i x = P.place i y) : x = y := by
  by_cases hx : (C i).cutInterior x <;> by_cases hy : (C i).cutInterior y
  · obtain ⟨a,t,t₀,tk,rfl⟩ := hx
    obtain ⟨b,u,u₀,uk,rfl⟩ := hy
    rw [P.place_inside i a t t₀ tk, P.place_inside i b u u₀ uk] at eq
    by_cases ab : a=b
    · subst b
      exact congrArg ((C i).request a).site ((P.runs i a).inj eq)
    · exact False.elim (P.new_new i a b t u ab t₀ tk u₀ uk eq)
  · obtain ⟨a,t,t₀,tk,rfl⟩ := hx
    rw [P.place_inside i a t t₀ tk, P.place_old hy] at eq
    exact False.elim (P.new_old i a t y t₀ tk hy eq)
  · obtain ⟨b,u,u₀,uk,rfl⟩ := hy
    rw [P.place_inside i b u u₀ uk, P.place_old hx] at eq
    exact False.elim (P.new_old i b u x u₀ uk hx eq.symm)
  · exact A.injective i x y hx hy ((P.place_old hx).symm.trans (eq.trans (P.place_old hy)))

noncomputable def embedding (i : Fin m) : Edge.Embedding (F i).order (hostOrder n) :=
  ⟨P.place i, fun eq => P.place_inj i eq⟩

private theorem mapped_name (i : Fin m) (e : Edge (F i).order) :
    (Edge.map (P.embedding i) e).val = Orientation.name (P.place i e.low, P.place i e.high) :=
  Leaf.name_ofDistinct (fun h => e.low_ne_high (P.place_inj i h))

theorem pays_requested_edge (i : Fin m) (a : Fin (C i).count)
    (t : Fin ((C i).kind a).length) :
    Edge.map (P.embedding i) (((C i).request a).edge t) = (P.runs i a).edge t := by
  apply Subtype.ext
  rw [P.mapped_name]
  have he : ((P.runs i a).edge t).val =
      Orientation.name ((P.runs i a).site t.castSucc, (P.runs i a).site t.succ) :=
    Leaf.name_ofDistinct (Graph.adj_ne ((P.runs i a).walk t))
  rw [he]
  rcases ((C i).request a).edge_ends t with q | q
  · rw [q.1, q.2, P.place_at_request, P.place_at_request]
  · rw [q.1, q.2, P.place_at_request, P.place_at_request]
    exact Orientation.name_swap ((P.runs i a).site t.castSucc, (P.runs i a).site t.succ)

theorem pays_exterior_name (e : Leaf.Occurrence F) (h : e ∈ exteriorOccurrences C) :
    (Edge.map (P.embedding e.1) e.2).val = exteriorName A.image e := by
  have hmem := List.mem_filter.mp h
  have he : e.2 ∈ (F e.1).graph.edges := Leaf.occurs_iff.mp hmem.1
  have hn : e.2 ∉ (C e.1).removed := of_decide_eq_true hmem.2
  have hr : e.2 ∈ (C e.1).keptGraph.edges := List.mem_filter.mpr ⟨he, decide_eq_true hn⟩
  have flags := ((C e.1).mem_keptGraph e.2).mp hr
  rw [P.mapped_name, P.place_old flags.2.1, P.place_old flags.2.2]
  rfl

private theorem occurrence_cases {e : Leaf.Occurrence F} (h : e ∈ Leaf.occurrences F) :
    e ∈ exteriorOccurrences C ∨
      ∃ (a : Fin (C e.1).count) (t : Fin ((C e.1).kind a).length),
        ((C e.1).request a).edge t = e.2 := by
  by_cases p : e.2 ∈ (C e.1).removed
  · obtain ⟨a, ha⟩ := ((C e.1).mem_removed e.2).mp p
    obtain ⟨t, _, q⟩ := List.mem_map.mp ha
    exact .inr ⟨a,t,q⟩
  · exact .inl (List.mem_filter.mpr ⟨h, decide_eq_true p⟩)

include P in
theorem finish : Nonempty (Packing n F) := by
  let get := fun e : Leaf.Occurrence F => Edge.map (P.embedding e.1) e.2
  have inj : ∀ {a b}, a ∈ Leaf.occurrences F → b ∈ Leaf.occurrences F →
      get a = get b → a=b := by
    intro a b ha hb eq
    rcases occurrence_cases (C := C) ha with ea | ⟨x,t,ea⟩ <;>
      rcases occurrence_cases (C := C) hb with eb | ⟨y,u,eb⟩
    · have vals := congrArg Subtype.val eq
      change (Edge.map (P.embedding a.1) a.2).val =
        (Edge.map (P.embedding b.1) b.2).val at vals
      rw [P.pays_exterior_name a ea, P.pays_exterior_name b eb] at vals
      exact eq_of_nodup_key _ _ A.originalEdgesDistinct ea eb vals
    · have r : get b = (P.runs b.1 y).edge u := by
        dsimp [get]
        rw [← eb, P.pays_requested_edge]
      have e : exteriorName A.image a = ((P.runs b.1 y).edge u).val :=
        (P.pays_exterior_name a ea).symm.trans (congrArg Subtype.val (eq.trans r))
      exact False.elim (A.unused a ea (e.symm ▸
        List.mem_map.mpr ⟨_, (P.runs b.1 y).edge_mem_graph u, rfl⟩))
    · have r : get a = (P.runs a.1 x).edge t := by
        dsimp [get]
        rw [← ea, P.pays_requested_edge]
      have e : exteriorName A.image b = ((P.runs a.1 x).edge t).val :=
        (P.pays_exterior_name b eb).symm.trans (congrArg Subtype.val (eq.symm.trans r))
      exact False.elim (A.unused b eb (e.symm ▸
        List.mem_map.mpr ⟨_, (P.runs a.1 x).edge_mem_graph t, rfl⟩))
    · have l : get a = (P.runs a.1 x).edge t := by
        dsimp [get]
        rw [← ea, P.pays_requested_edge]
      have r : get b = (P.runs b.1 y).edge u := by
        dsimp [get]
        rw [← eb, P.pays_requested_edge]
      let aa : CropAddress C := ⟨a.1,x⟩
      let bb : CropAddress C := ⟨b.1,y⟩
      have rr := l.symm.trans (eq.trans r)
      have i : a.1 = b.1 := by
        apply Classical.byContradiction
        intro ne
        exact P.separateEdges aa bb (fun h => ne (congrArg (fun w : CropAddress C => w.1) h)) t u rr
      rcases a with ⟨i₀,e⟩
      rcases b with ⟨i₁,f⟩
      change i₀=i₁ at i
      subst i₁
      change Edge.map (P.embedding i₀) e = Edge.map (P.embedding i₀) f at eq
      exact congrArg (fun e => Sigma.mk i₀ e) (Leaf.map_edge_inj (P.embedding i₀) eq)
  have nd := nodup_key_of_injective_on _ get (Leaf.occurrences_unique F) inj
  rw [Leaf.map_occurrences (P.embedding)] at nd
  exact ⟨⟨P.embedding, nd⟩⟩

end PaidCrops
end BHPT.PathCase
