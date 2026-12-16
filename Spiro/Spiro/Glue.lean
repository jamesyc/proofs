module
public import Spiro.Colors

/-!
# Gluing actual edge signings

The only operations combining signings are a cut at one edge, and a union
of two disjoint fans with a common hub.  The latter overlap at exactly one
vertex, never on an edge.  Nonedges can be assigned arbitrarily.
-/
@[expose] public section
namespace Spiro
open SimpleGraph Finset
variable {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsTree)
  {u v i j k : Fin n} {I J S T : Finset (Fin n)} {σ τ : Sym2 (Fin n) → Bool}

def Same (σ τ : Sym2 (Fin n) → Bool) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, pathSum h σ i j = pathSum h τ i j

theorem Same.sub {h : G.IsTree} (he : Same h σ τ S) (hs : T ⊆ S) : Same h σ τ T :=
  fun i hi j hj => he i (hs hi) j (hs hj)

theorem Same.fees {h : G.IsTree} (he : Same h σ τ S) (hi : i ∈ S) (hj : j ∈ S) :
    fee h σ i j = fee h τ i j := congrArg (|·|) (he i hi j hj)

theorem Same.blocks {h : G.IsTree} (he : Same h σ τ S) : block h σ S = block h τ S :=
  rect_congr (fun _ hi _ hj => he.fees hi hj)

def ClosedPaths (S : Finset (Fin n)) : Prop :=
  ∀ ⦃i j k⦄, i ∈ S → j ∈ S → k ∈ (route h i j).support → k ∈ S

def Within (S : Finset (Fin n)) (e : Sym2 (Fin n)) : Prop := ∀ x ∈ e, x ∈ S

theorem same_of_edges (hc : ClosedPaths h S)
    (he : ∀ e ∈ G.edgeSet, Within S e → σ e = τ e) : Same h σ τ S := by
  intro i hi j hj
  apply pathSum_congr
  intro e hmem
  apply he e ((route h i j).edges_subset_edgeSet hmem)
  intro x hx
  exact hc hi hj (Walk.mem_support_of_mem_edges hmem hx)

theorem patch_branch (ha : G.Adj u v) (σ τ : Sym2 (Fin n) → Bool) (b : Bool) :
    ∃ ρ, Same h ρ σ (branch h u v) ∧ Same h ρ τ (branch h v u) ∧ ρ s(u,v) = b := by
  classical
  let ρ := fun e => if Within (branch h u v) e then σ e
                    else if Within (branch h v u) e then τ e else b
  have hu : ¬ Within (branch h u v) s(u,v) :=
    fun he => branch_base h ha (he u (Sym2.mem_mk_left _ _))
  have hv : ¬ Within (branch h v u) s(u,v) :=
    fun he => branch_base h ha.symm (he v (Sym2.mem_mk_right _ _))
  refine ⟨ρ, same_of_edges h (fun _ _ _ => branch_closed h ha) ?_,
    same_of_edges h (fun _ _ _ => branch_closed h ha.symm) ?_, by simp [ρ,hu,hv]⟩
  · intro e _ hw
    simp [ρ,hw]
  · intro e
    induction e using Sym2.ind with
    | mk i j =>
      intro _ hw
      have hx : ¬ Within (branch h u v) s(i,j) := fun hn =>
        Finset.disjoint_left.mp (branch_disj h ha)
          (hn i (Sym2.mem_mk_left _ _)) (hw i (Sym2.mem_mk_left _ _))
      simp [ρ,hw,hx]

theorem fan_inside (hf : Fan G u I) (ha : G.Adj u v) (hv : v ∉ I) :
    {u} ∪ forest h u I ⊆ branch h v u := by
  intro x hx
  rcases mem_union.mp hx with hh | hh
  · rw [mem_singleton.mp hh]; exact branch_tip _ _ _
  · exact (branch_flip h ha.symm).mpr (Finset.disjoint_left.mp (forest_separate h ha hf hv).symm hh)

theorem fan_closed (hf : Fan G u I) : ClosedPaths h ({u} ∪ forest h u I) := by
  intro i j k hi hj hk
  by_contra hn
  have hk' : u ≠ k := by intro he; subst k; simp at hn
  obtain ⟨v, ha, hx⟩ := branch_exists h hk'
  have hv : v ∉ I := fun hv => hn <| mem_union_right _ ((mem_forest h).mpr ⟨v,hv,hx⟩)
  have hs := fan_inside h hf ha hv
  exact Finset.disjoint_left.mp (branch_disj h ha) hx (branch_closed h ha.symm (hs hi) (hs hj) hk)

theorem patch_fans (hf : Fan G u I) (hg : Fan G u J) (hd : Disjoint I J)
    (σ τ : Sym2 (Fin n) → Bool) :
    ∃ ρ, Same h ρ σ ({u} ∪ forest h u I) ∧ Same h ρ τ ({u} ∪ forest h u J) := by
  classical
  let ρ := fun e => if Within ({u} ∪ forest h u I) e then σ e else τ e
  have hm : ∀ x ∈ ({u} ∪ forest h u I), x ∈ ({u} ∪ forest h u J) → x = u := by
    intro x hx hy
    by_contra hn
    have hx' := (mem_union.mp hx).resolve_left (mt mem_singleton.mp hn)
    have hy' := (mem_union.mp hy).resolve_left (mt mem_singleton.mp hn)
    exact Finset.disjoint_left.mp (forest_disj h hf hg hd) hx' hy'
  refine ⟨ρ, same_of_edges h (fan_closed h hf) ?_, same_of_edges h (fan_closed h hg) ?_⟩
  · intro e _ hw; exact ite_eq_left hw
  · intro e
    induction e using Sym2.ind with
    | mk i j =>
      intro he hw
      have hn : ¬ Within ({u} ∪ forest h u I) s(i,j) := by
        intro hv
        have hi := hm i (hv _ (Sym2.mem_mk_left _ _)) (hw _ (Sym2.mem_mk_left _ _))
        have hj := hm j (hv _ (Sym2.mem_mk_right _ _)) (hw _ (Sym2.mem_mk_right _ _))
        exact (G.mem_edgeSet.mp he).ne (hi.trans hj.symm)
      exact ite_eq_right hn

theorem one_fan (ha : G.Adj u v) : Fan G u {v} :=
  fun _ hw => (mem_singleton.mp hw).symm ▸ ha

@[simp] theorem forest_one (u v : Fin n) : forest h u {v} = branch h u v := by
  ext x
  simp [mem_forest]

theorem sum_rooted (σ : Sym2 (Fin n) → Bool) (ha : G.Adj u v) (hi : i ∈ branch h u v) :
    pathSum h σ u i = sign (σ s(u,v)) + pathSum h σ v i := by
  rw [pathSum_via h σ ((mem_branch h).mp hi), pathSum_edge h σ ha]

theorem sum_trees (σ : Sym2 (Fin n) → Bool) (hf : Fan G u I) (hg : Fan G u J)
    (hd : Disjoint I J) (hi : i ∈ forest h u I) (hj : j ∈ {u} ∪ forest h u J) :
    pathSum h σ i j = pathSum h σ u i + pathSum h σ u j := by
  rcases mem_union.mp hj with hu|hj
  · rw [mem_singleton.mp hu, pathSum_self, add_zero, pathSum_sym]
  · exact forest_sum h σ hf hg hd hi hj

end Spiro
