module
public import Spiro.PairSums

/-!
# A double star as an ordinary finite simple graph

Both centers and both sets of leaves are explicit. We prove connectedness
and bound the edge count, then use the finite tree criterion.
-/
@[expose] public section
namespace Spiro
open SimpleGraph Finset

structure Frame (n : ℕ) where
  u : Fin n
  v : Fin n
  s : Finset (Fin n)
  t : Finset (Fin n)
  uv : u ≠ v
  us : u ∉ s
  ut : u ∉ t
  vs : v ∉ s
  vt : v ∉ t
  st : Disjoint s t
  full : ({u} ∪ s) ∪ ({v} ∪ t) = univ

namespace Frame
variable {n : ℕ}

theorem exists_frame (hn : 2 ≤ n) (p : ℕ) (hp : p ≤ n-2) :
    ∃ d : Frame n, d.s.card = p := by
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have huv : u ≠ v := by simp [u,v]
  let r := (univ.erase u).erase v
  have hr : r.card = n-2 := by
    simp [r, card_erase_of_mem, huv.symm, Nat.sub_sub]
  obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq (s := r) (n := p) (by omega)
  have hu : u ∉ r := by simp [r]
  have hv : v ∉ r := by simp [r]
  refine ⟨⟨u, v, s, r \ s, huv, fun h => hu (hs h), fun h => hu (mem_sdiff.mp h).1,
    fun h => hv (hs h), fun h => hv (mem_sdiff.mp h).1, disjoint_sdiff, ?_⟩, hcard⟩
  · ext i
    by_cases hi : i = u
    · simp [hi]
    by_cases hj : i = v
    · simp [hj]
    have hir : i ∈ r := by simp [r, hi, hj]
    by_cases h : i ∈ s <;> simp [h, hir]

variable (d : Frame n)

theorem disj : Disjoint ({d.u} ∪ d.s) ({d.v} ∪ d.t) := by
  rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
  exact ⟨⟨disjoint_singleton_left.mpr (by simpa using d.uv), disjoint_singleton_left.mpr d.ut⟩,
    disjoint_singleton_right.mpr d.vs, d.st⟩

theorem size : (mass d.s + 1) + (mass d.t + 1) = n := by
  have h := congrArg mass d.full
  rw [mass_join d.disj, mass_join (disjoint_singleton_left.mpr d.us),
    mass_join (disjoint_singleton_left.mpr d.vt), mass_one, mass_one, mass_univ] at h
  omega

def graph : SimpleGraph (Fin n) where
  Adj i j := (i = d.u ∧ j ∈ insert d.v d.s) ∨ (j = d.u ∧ i ∈ insert d.v d.s) ∨
    (i = d.v ∧ j ∈ d.t) ∨ (j = d.v ∧ i ∈ d.t)
  symm := by constructor; intro i j h; tauto
  loopless := by
    constructor
    intro i
    have hu := d.us
    have hv := d.vt
    have hn := d.uv
    simp only [mem_insert]
    grind

theorem centers : d.graph.Adj d.u d.v := Or.inl ⟨rfl, mem_insert_self _ _⟩

theorem left {i : Fin n} (hi : i ∈ d.s) : d.graph.Adj d.u i :=
  Or.inl ⟨rfl, mem_insert_of_mem hi⟩

theorem right {i : Fin n} (hi : i ∈ d.t) : d.graph.Adj d.v i :=
  Or.inr (Or.inr (Or.inl ⟨rfl, hi⟩))

theorem connected : d.graph.Connected := by
  let : Nonempty (Fin n) := ⟨d.u⟩
  have h : ∀ i, d.graph.Reachable d.u i := by
    intro i
    have hm : i ∈ ({d.u} ∪ d.s) ∪ ({d.v} ∪ d.t) := d.full.symm ▸ mem_univ i
    simp only [mem_union, mem_singleton] at hm
    rcases hm with (rfl|hi)|(rfl|hi)
    · exact Reachable.refl _
    · exact (d.left hi).reachable
    · exact d.centers.reachable
    · exact d.centers.reachable.trans (d.right hi).reachable
  exact ⟨fun i j => (h i).symm.trans (h j)⟩

theorem tree : d.graph.IsTree := by
  let a := (insert d.v d.s).image fun i => s(d.u,i)
  let b := d.t.image fun i => s(d.v,i)
  have hsub : d.graph.edgeSet ⊆ ↑(a ∪ b) := by
    intro e
    induction e using Sym2.ind with
    | mk i j =>
      intro he
      change _ ∈ a ∪ b
      rcases (d.graph.mem_edgeSet.mp he) with ⟨rfl, hj⟩|⟨rfl, hi⟩|⟨rfl, hj⟩|⟨rfl, hi⟩
      · exact mem_union_left _ (mem_image_of_mem _ hj)
      · rw [Sym2.eq_swap]; exact mem_union_left _ (mem_image_of_mem _ hi)
      · exact mem_union_right _ (mem_image_of_mem _ hj)
      · rw [Sym2.eq_swap]; exact mem_union_right _ (mem_image_of_mem _ hi)
  have he := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset] at he
  have ha : a.card ≤ d.s.card + 1 := card_image_le.trans_eq (card_insert_of_notMem d.vs)
  have hb : b.card ≤ d.t.card := card_image_le
  have hh := card_union_le a b
  have hsize := d.size
  unfold mass at hsize
  have hc := d.connected.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_fin, Nat.card_coe_set_eq] at hc
  refine isTree_iff_connected_and_card.mpr ⟨d.connected, ?_⟩
  rw [Nat.card_fin, Nat.card_coe_set_eq]
  omega

theorem cover (i j : Fin n) (hij : d.graph.Adj i j) :
    i = d.u ∨ i = d.v ∨ j = d.u ∨ j = d.v := by
  rcases hij with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> tauto

theorem degrees :
    Nat.card {i // d.graph.Adj d.u i} = d.s.card + 1 ∧
    Nat.card {i // d.graph.Adj d.v i} = d.t.card + 1 := by
  have hu : {i | d.graph.Adj d.u i} = (↑(insert d.v d.s) : Set (Fin n)) := by
    ext i
    have := d.ut
    have := d.us
    have := d.uv
    simp only [Set.mem_ofPred_eq, graph, mem_insert, mem_coe]
    grind
  have hv : {i | d.graph.Adj d.v i} = (↑(insert d.u d.t) : Set (Fin n)) := by
    ext i
    have := d.vt
    have := d.uv
    simp only [Set.mem_ofPred_eq, graph, mem_insert, mem_coe]
    grind
  change Nat.card ↥{i | d.graph.Adj d.u i} = _ ∧ Nat.card ↥{i | d.graph.Adj d.v i} = _
  rw [hu, hv, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    Set.ncard_coe_finset, Set.ncard_coe_finset, card_insert_of_notMem d.vs,
    card_insert_of_notMem d.ut]
  exact ⟨rfl, rfl⟩

theorem balanced (h₁ : mass d.s - mass d.t ≤ 1) (h₂ : mass d.t - mass d.s ≤ 1) :
    BalancedDoubleStar d.graph := by
  refine ⟨d.u, d.v, d.centers, d.cover, ?_⟩
  rw [d.degrees.1, d.degrees.2]
  unfold mass at *
  omega

end Frame
end Spiro
