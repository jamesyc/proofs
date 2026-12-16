module
public import ErdosPosa.Retirement

@[expose] public section
namespace ErdosPosa

def TreeDecomposition.restrict {V : Type} {G : Graph V} {R S : Region V} {w : Nat}
    (d : TreeDecomposition G R w) (h : ∀ ⦃v⦄, S v → R v) : TreeDecomposition G S w where
  order := d.order
  tree := d.tree
  connected := d.connected
  acyclic := d.acyclic
  bag := d.bag
  bound := d.bound
  covers := fun {_} hv => d.covers (h hv)
  edge_covered := fun {_ _} hu hv he => d.edge_covered (h hu) (h hv) he
  trace := d.trace

/-- Section 5 for connected patterns, given the excluded-disjoint-union
width estimate and the retirement existence lemma. The latter is not an
external citation and is a separate formalization obligation. -/
theorem connected_reduction {V P : Type} {H : Graph P} {G : Graph V} {R : Region V}
    (hc : Connected H) {k cost w : Nat}
    (hk : ¬Nonempty (Packing H G R (k+1)))
    (excluded_width : (¬HasModel (copyGraph H (k+1)) G R) →
      Nonempty (TreeDecomposition G R w))
    (retire : ∀ S, TreeDecomposition G S w → HasModel H G S →
      Nonempty (Retirement H G S cost)) :
    ∃ Z : List V, Z.length ≤ cost*k ∧ Cover H G R Z := by
  obtain ⟨tw⟩ := excluded_width (fun hh => hk (copyPacking_iff.mpr hh))
  exact cover_of_retirement hc (fun S sub hm => retire S (tw.restrict sub) hm)
    k R (fun {_} h => h) hk

theorem covers_append {V P : Type} {H : Graph P} {G : Graph V}
    {R : Region V} {Z Y : List V}
    (h : Cover H G (minusList R Z) Y) : Cover H G R (Z ++ Y) := by
  intro ⟨M, hM⟩
  apply h
  refine ⟨M, ?_⟩
  intro v hv
  have hh := hM hv
  exact ⟨⟨hh.1, fun hz => hh.2 (List.mem_append_left Y hz)⟩,
    fun hy => hh.2 (List.mem_append_right Z hy)⟩

/-- Section 1: first hit the connected grid, then pierce the remaining H-models.
The width estimate and piercing inequality remain explicit hypotheses, as does
the input that a grid packing produces a packing of the target. -/
theorem transfer_cover {V P Q : Type} {H : Graph P} {J : Graph Q} {G : Graph V}
    {R : Region V} {k c d w : Nat}
    (hk : ¬Nonempty (Packing H G R (k+1)))
    (grid_contains : Model H J)
    (hit_grid : (¬Nonempty (Packing J G R (k+1))) →
      ∃ Z : List V, Z.length ≤ c ∧ Cover J G R Z)
    (grid_free : ∀ S, (∀ ⦃v⦄, S v → R v) → (¬HasModel J G S) → Nonempty (TreeDecomposition G S w))
    (pierce : ∀ S, TreeDecomposition G S w →
      (¬Nonempty (Packing H G S (k+1))) →
      ∃ Y : List V, Y.length ≤ d ∧ Cover H G S Y) :
    ∃ Z : List V, Z.length ≤ c+d ∧ Cover H G R Z := by
  obtain ⟨Z,hZ,hgrid⟩ := hit_grid (fun ⟨p⟩ => hk ⟨p.compose grid_contains⟩)
  obtain ⟨tw⟩ := grid_free _ (fun {_} hv => hv.1) hgrid
  have hp : ¬Nonempty (Packing H G (minusList R Z) (k+1)) := by
    intro ⟨p⟩
    exact hk ⟨{ p with within := fun i _ hv => (p.within i hv).1 }⟩
  obtain ⟨Y,hY,hcover⟩ := pierce _ tw hp
  exact ⟨Z ++ Y, by simp only [List.length_append]; omega, covers_append hcover⟩

end ErdosPosa
