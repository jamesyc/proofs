module
public import BHPT.Degrees
public import BHPT.PinMergePaths
public import BHPT.SmallCoreForestLoad

@[expose] public section

namespace BHPT.SmallCore.Coloring
open AtomPrep.PinMerge

noncomputable def component (H : Graph w) (a : Fin w) : List (Fin w) := by
  classical
  exact (List.finRange w).filter (fun z => decide (Connected H.Adj a z))

theorem mem_component {H : Graph w} {a z : Fin w} :
    z∈component H a↔Connected H.Adj a z := by
  classical simp [component]

theorem component_nd (H : Graph w) (a : Fin w) : (component H a).Nodup := by
  classical exact (List.nodup_finRange _).filter _

theorem component_next {H : Graph w} {a x y : Fin w}
    (hx : x∈component H a) (e : H.Adj x y) : y∈component H a :=
  mem_component.mpr (connect_trans (mem_component.mp hx) (.next e (.same y)))

theorem component_eq {H : Graph w} {a b : Fin w} (h : b∈component H a) :
    component H a=component H b := by
  classical
  unfold component
  apply List.filter_congr
  intro z _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have toB := mem_component.mp h
  exact ⟨connect_trans (connect_symm (fun e => H.adj_symm e) toB),connect_trans toB⟩

theorem reach_induce {H : Graph w} {a x y : Fin w} (hx : x∈component H a)
    (h : Connected H.Adj x y) : Connected (H.induce (component H a)).Adj x y := by
  induction h with
  | same => exact .same _
  | @next x z y e _ ih =>
    have hz := component_next hx e
    obtain ⟨f,fm,ends⟩ := e
    have proof : (H.induce (component H a)).Adj x z := by
      refine ⟨f,(H.mem_induce _ f).mpr ⟨fm,?_⟩,ends⟩
      exact ends.elim (fun h => ⟨h.1 ▸ hx,h.2 ▸ hz⟩)
        (fun h => ⟨h.2 ▸ hz,h.1 ▸ hx⟩)
    exact .next proof (ih hz)

private theorem cross_of_reach {H : Graph w} {r t : Fin w} (A : List (Fin w))
    (h : Connected H.Adj r t) (hr : r∈A) (ht : t∉A) :
    ∃ e∈H.edges,(e.low∈A ∧ e.high∉A) ∨ (e.high∈A ∧ e.low∉A) := by
  induction h with
  | same => exact False.elim (ht hr)
  | @next x y z adj _ ih =>
    by_cases hm : y∈A
    · exact ih hm ht
    · obtain ⟨e,em,⟨lo,hi⟩|⟨hi,lo⟩⟩ := adj
      · exact ⟨e,em,.inl ⟨lo ▸ hr,hi ▸ hm⟩⟩
      · exact ⟨e,em,.inr ⟨hi ▸ hr,lo ▸ hm⟩⟩

/-- A finite component has at least its vertex count minus one edges.
Build a connected spanning set one fresh crossing edge at a time. -/
theorem connected_edge_lower (H : Graph w) (r : Fin w) (L : List (Fin w))
    (hr : r∈L) (nd : L.Nodup) (reach : ∀ x∈L,Connected H.Adj r x)
    (inside : ∀ e∈H.edges,e.low∈L ∧ e.high∈L) : L.length≤H.edges.length+1 := by
  classical
  suffices grow : ∀ (k : Nat) (A : List (Fin w)) (E : List (Edge w))
      (aND : A.Nodup) (eND : E.Nodup) (rA : r∈A) (aL : A⊆L) (eH : E⊆H.edges)
      (eA : ∀ e∈E,e.low∈A ∧ e.high∈A)
      (count : A.length=E.length+1) (todo : L.length≤A.length+k),
      L.length≤H.edges.length+1 by
    apply grow L.length [r] [] (by simp) (by simp) List.mem_cons_self
    · intro x hx
      exact List.mem_singleton.mp hx ▸ hr
    · simp
    · simp
    · simp
    · simp
  intro k A E aND eND rA aL eH eA count todo
  induction k generalizing A E with
  | zero =>
    have h := eND.length_le_of_subset eH
    omega
  | succ k ih =>
    by_cases all : L⊆A
    · have h := nd.length_le_of_subset all
      have p := eND.length_le_of_subset eH
      omega
    · obtain ⟨x,hx,no⟩ : ∃ x∈L,x∉A := by
        apply Classical.byContradiction
        intro h
        apply all
        intro x hx
        exact Classical.byContradiction (fun no => h ⟨x,hx,no⟩)
      obtain ⟨e,em,split⟩ := cross_of_reach A (reach x hx) rA no
      have fresh : e∉E := by
        intro old
        exact split.elim (fun s => s.2 (eA e old).2) (fun s => s.2 (eA e old).1)
      have put (y : Fin w) (new : y∉A) (yL : y∈L)
          (ends : e.low∈y::A ∧ e.high∈y::A) : L.length≤H.edges.length+1 := by
        apply ih (y::A) (e::E) (List.nodup_cons.mpr ⟨new,aND⟩)
          (List.nodup_cons.mpr ⟨fresh,eND⟩) (List.mem_cons_of_mem _ rA)
        · exact fun u hu => (List.mem_cons.mp hu).elim (fun h => h.symm ▸ yL) (fun h => aL h)
        · exact fun f hf => (List.mem_cons.mp hf).elim (fun h => h.symm ▸ em) (fun h => eH h)
        · intro f hf
          rcases List.mem_cons.mp hf with same|old
          · exact same.symm ▸ ends
          · exact ⟨List.mem_cons_of_mem _ (eA f old).1,List.mem_cons_of_mem _ (eA f old).2⟩
        · simp only [List.length_cons] at *
          omega
        · simp only [List.length_cons] at *
          omega
      exact split.elim (fun s => put e.high s.2 (inside e em).2
          ⟨List.mem_cons_of_mem _ s.1,List.mem_cons_self⟩)
        (fun s => put e.low s.2 (inside e em).1
          ⟨List.mem_cons_self,List.mem_cons_of_mem _ s.1⟩)

theorem component_edge_lower (H : Graph w) (r : Fin w) :
    (component H r).length≤(H.induce (component H r)).edges.length+1 :=
  connected_edge_lower _ r _ (mem_component.mpr (.same r)) (component_nd H r)
    (fun _ h => reach_induce (mem_component.mpr (.same r)) (mem_component.mp h))
    (fun e h => ((H.mem_induce _ e).mp h).2)

end BHPT.SmallCore.Coloring
