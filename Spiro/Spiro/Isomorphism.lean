module
public import Spiro.Shapes

/-!
# Uniqueness up to graph isomorphism

Order the centers by degree. Equal leaf counts then give two bijections,
which extend to an isomorphism by matching the centers.
-/
@[expose] public section
namespace Spiro
open SimpleGraph Finset
variable {n : ℕ} {G H : SimpleGraph (Fin n)}

namespace Frame
variable {d e : Frame n} (f : d.s ≃ e.s) (g : d.t ≃ e.t)

def relabel (i : Fin n) : Fin n :=
  if hi : i ∈ d.s then f ⟨i,hi⟩
  else if hj : i ∈ d.t then g ⟨i,hj⟩
  else if i = d.u then e.u else e.v

theorem relabel_u : relabel f g d.u = e.u := by simp [relabel,d.us,d.ut]
theorem relabel_v : relabel f g d.v = e.v := by simp [relabel,d.vs,d.vt,d.uv.symm]

theorem relabel_s {i} (hi : i ∈ d.s) : relabel f g i = f ⟨i,hi⟩ := by
  simp [relabel,hi]

theorem relabel_t {i} (hi : i ∈ d.t) : relabel f g i = g ⟨i,hi⟩ := by
  simp [relabel,hi,Finset.disjoint_left.mp d.st.symm hi]

theorem relabel_inv : Function.LeftInverse (relabel f.symm g.symm) (relabel f g) := by
  intro i
  have hi : i ∈ ({d.u} ∪ d.s) ∪ ({d.v} ∪ d.t) := d.full.symm ▸ mem_univ _
  simp only [mem_union,mem_singleton] at hi
  rcases hi with (rfl|hi)|(rfl|hi)
  · rw [relabel_u,relabel_u]
  · rw [relabel_s f g hi,relabel_s f.symm g.symm (f ⟨i,hi⟩).property, Equiv.symm_apply_apply]
  · rw [relabel_v,relabel_v]
  · rw [relabel_t f g hi,relabel_t f.symm g.symm (g ⟨i,hi⟩).property, Equiv.symm_apply_apply]

theorem relabel_adj {i j} (hij : d.graph.Adj i j) :
    e.graph.Adj (relabel f g i) (relabel f g j) := by
  have hl : ∀ i ∈ insert d.v d.s, e.graph.Adj (relabel f g d.u) (relabel f g i) := by
    intro i hi
    rw [relabel_u]
    rcases mem_insert.mp hi with rfl|hi
    · rw [relabel_v]; exact e.centers
    · rw [relabel_s f g hi]; exact e.left (f ⟨i,hi⟩).property
  have hr : ∀ i ∈ d.t, e.graph.Adj (relabel f g d.v) (relabel f g i) := by
    intro i hi
    rw [relabel_v,relabel_t f g hi]
    exact e.right (g ⟨i,hi⟩).property
  rcases hij with ⟨rfl,hj⟩|⟨rfl,hi⟩|⟨rfl,hj⟩|⟨rfl,hi⟩
  · exact hl _ hj
  · exact (hl _ hi).symm
  · exact hr _ hj
  · exact (hr _ hi).symm

theorem iso_of_sizes (hs : d.s.card = e.s.card) (ht : d.t.card = e.t.card) :
    Nonempty (d.graph ≃g e.graph) := by
  let f := Finset.equivOfCardEq hs
  let g := Finset.equivOfCardEq ht
  refine ⟨⟨⟨relabel f g,relabel f.symm g.symm,relabel_inv f g,relabel_inv f.symm g.symm⟩,?_⟩⟩
  intro i j
  change e.graph.Adj (relabel f g i) (relabel f g j) ↔ d.graph.Adj i j
  refine ⟨fun h => ?_, relabel_adj f g⟩
  have hh := relabel_adj f.symm g.symm h
  rwa [relabel_inv f g i,relabel_inv f g j] at hh

end Frame

theorem ordered_frame (h : G.IsTree) (hb : BalancedDoubleStar G) :
    ∃ d : Frame n, d.graph = G ∧ d.s.card = (n-2)/2 := by
  obtain ⟨u,v,ha,hc,hd⟩ := hb
  obtain ⟨i,j,hij,hh,hl,hr⟩ : ∃ i j, G.Adj i j ∧ Covers G i j ∧
      Nat.card {x // G.Adj i x} ≤ Nat.card {x // G.Adj j x} ∧
      Nat.card {x // G.Adj j x} ≤ Nat.card {x // G.Adj i x} + 1 := by
    by_cases he : Nat.card {x // G.Adj u x} ≤ Nat.card {x // G.Adj v x}
    · exact ⟨u,v,ha,hc,he,by omega⟩
    · exact ⟨v,u,ha.symm,Covers.swap hc,by omega,by omega⟩
  obtain ⟨d,rfl,rfl,rfl⟩ := cover_frame h hij hh
  rw [d.degrees.1,d.degrees.2] at hl hr
  have := d.size
  unfold mass at this
  exact ⟨d,rfl,by omega⟩

theorem balanced_iso (h : G.IsTree) (k : H.IsTree) (hg : BalancedDoubleStar G)
    (hh : BalancedDoubleStar H) : Nonempty (G ≃g H) := by
  obtain ⟨d,rfl,hd⟩ := ordered_frame h hg
  obtain ⟨e,rfl,he⟩ := ordered_frame k hh
  have hs := d.size
  have ht := e.size
  unfold mass at hs ht
  exact Frame.iso_of_sizes (hd.trans he.symm) (by omega)

theorem star_adj (h : G.IsTree) {u : Fin n} (hu : ∀ i, i ≠ u → G.Adj u i) (i j : Fin n) :
    G.Adj i j ↔ i ≠ j ∧ (i = u ∨ j = u) := by
  constructor
  · intro ha
    refine ⟨ha.ne, or_iff_not_imp_left.mpr fun hi => ?_⟩
    by_contra hj
    have he := hue_adj h ha
    rw [hue_adj h (hu i hi),hue_adj h (hu j hj),Bool.not_not] at he
    simp at he
  · rintro ⟨hne,rfl|rfl⟩
    · exact hu _ hne.symm
    · exact (hu _ hne).symm

theorem star_iso (h : G.IsTree) (k : H.IsTree) (hg : IsStar G) (hh : IsStar H) :
    Nonempty (G ≃g H) := by
  obtain ⟨u,hu⟩ := hg
  obtain ⟨v,hv⟩ := hh
  let e := Equiv.swap u v
  have he : e u = v := Equiv.swap_apply_left _ _
  refine ⟨⟨e,?_⟩⟩
  intro i j
  change H.Adj (e i) (e j) ↔ G.Adj i j
  rw [star_adj h hu,star_adj k hv,← he]
  simp

end Spiro
