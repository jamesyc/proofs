module
public import ErdosPosa.Spanning
public import ErdosPosa.Counting

@[expose] public section
namespace ErdosPosa

noncomputable def branchList {V P : Type} {H : Graph P} {G : Graph V}
    (M : Model H G) (L : List V) (i : P) : List V := by
  classical
  exact L.filter (fun x => decide (M.branch i x))

theorem mem_branchList {V P : Type} {H : Graph P} {G : Graph V}
    {M : Model H G} {L : List V} {i : P} {x : V} :
    x ∈ branchList M L i ↔ x ∈ L ∧ M.branch i x := by
  classical
  simp [branchList]

private theorem count_filter {A : Type} (L : List A) (b : A → Bool) :
    (L.filter b).length = (L.map (fun i => (b i).toNat)).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases h : b x <;> simp [h,ih,Nat.add_comm]

private theorem unique_sum {A : Type} (L : List A) (b : A → Bool) (hn : L.Nodup)
    (hu : ∀ x y, b x = true → b y = true → x = y) :
    (L.map (fun i => (b i).toNat)).sum ≤ 1 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hn := List.nodup_cons.mp hn
    cases h : b x
    · simpa [h] using ih hn.2
    · simp only [List.map_cons,List.sum_cons,h,Bool.toNat_true]
      have z : ∀ y ∈ xs, (b y).toNat = 0 := by
        intro y hy
        cases hy' : b y
        · rfl
        · exact False.elim (hn.1 (hu x y h hy' ▸ hy))
      rw [List.map_congr_left z, List.map_const', List.sum_replicate_nat]
      simp

private theorem branch_sum_le {V P : Type} {H : Graph P} {G : Graph V}
    (M : Model H G) (L : List V) (ps : List P) (hps : ps.Nodup) :
    ((ps.map (branchList M L)).map List.length).sum ≤ L.length := by
  classical
  let f := fun i v => (decide (M.branch i v)).toNat
  simp only [List.map_map,Function.comp_def,branchList,count_filter]
  change (ps.map (fun i => (L.map (f i)).sum)).sum ≤ L.length
  rw [double_count ps L f]
  induction L with
  | nil => simp
  | cons v L ih =>
    have hh := unique_sum ps (fun i => decide (M.branch i v)) hps
      (fun i j hi hj => M.disjoint (of_decide_eq_true hi) (of_decide_eq_true hj))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    change (ps.map (fun i => (decide (M.branch i v)).toNat)).sum +
      (L.map (fun x => (ps.map (fun i => f i x)).sum)).sum ≤ L.length+1
    omega

private theorem length_flat_of_length {A B : Type} (ps : List A)
    (f : A → List B) : (ps.flatMap f).length = (ps.map (fun i => (f i).length)).sum := by
  induction ps with
  | nil => rfl
  | cons i ps ih => simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,ih]

private theorem length_sum_mono {A : Type} (L : List A) (f g : A → Nat)
    (h : ∀ a ∈ L, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

/-- A model on at most s listed vertices can be described by at most
s + |E(H)| host edges: use a tree in each branch set and one adjacency
per target edge. The edge list `pairs` covers each target edge in one
orientation, and is not otherwise assumed to have minimum length. -/
theorem sparse_model {V P : Type} {H : Graph P} {G : Graph V}
    (M : Model H G) (L : List V) (hL : M.In (fun v => v ∈ L))
    (ps : List P) (hps : ps.Nodup) (allP : ∀ i, i ∈ ps)
    (pairs : List (P×P)) (hPairs : ∀ {i j}, H.adj i j → (i,j) ∈ pairs ∨ (j,i) ∈ pairs) :
    ∃ E : List (V×V), E.length ≤ L.length+pairs.length ∧
      ∃ S : Model H (keepEdges G E), S.branch = M.branch := by
  classical
  let root i := Classical.choose (M.inhabit i)
  have hr (i : P) : M.branch i (root i) := Classical.choose_spec (M.inhabit i)
  have ex (i : P) := retain_spanning_edges (branchList M L i) (hr i)
    (fun {_} hv => mem_branchList.mpr ⟨hL ⟨i,hv⟩,hv⟩) (fun {v} hv => M.connected i (root i) v (hr i) hv)
  let forest i := Classical.choose (ex i)
  have forest_spec (i : P) := Classical.choose_spec (ex i)
  let forestEdges := ps.flatMap forest
  let cross (e : P×P) : Option (V×V) :=
    if ha : H.adj e.1 e.2 then
      some (Classical.choose (M.edges ha), Classical.choose (Classical.choose_spec (M.edges ha)))
    else none
  let E := forestEdges ++ pairs.filterMap cross
  have hadj {i j : P} (he : H.adj i j) (hm : (i,j) ∈ pairs) :
      ∃ u v, M.branch i u ∧ M.branch j v ∧ (keepEdges G E).adj u v := by
    obtain ⟨u,v,hu,hv,hG,hc⟩ :
        ∃ u v, M.branch i u ∧ M.branch j v ∧ G.adj u v ∧ cross (i,j) = some (u,v) := by
      let u := Classical.choose (M.edges he)
      let v := Classical.choose (Classical.choose_spec (M.edges he))
      obtain ⟨hu,hv,hG⟩ := Classical.choose_spec (Classical.choose_spec (M.edges he))
      exact ⟨u,v,hu,hv,hG,by simp [cross,he,u,v]⟩
    exact ⟨u,v,hu,hv,hG,Or.inl (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_,hm,hc⟩))⟩
  refine ⟨E,?_,⟨{
    branch := M.branch
    inhabit := M.inhabit
    disjoint := M.disjoint
    connected := ?_
    edges := ?_
  },rfl⟩⟩
  · have hn : forestEdges.length ≤ L.length := by
      unfold forestEdges
      rw [length_flat_of_length]
      have hb := length_sum_mono ps (fun i => (forest i).length)
        (fun i => (branchList M L i).length) (fun i _ =>
          Nat.le_trans (Nat.le_add_right _ 1) (forest_spec i).1)
      exact Nat.le_trans hb (by simpa only [List.map_map,Function.comp_def] using branch_sum_le M L ps hps)
    simpa only [E,List.length_append] using Nat.add_le_add hn (List.length_filterMap_le cross pairs)
  · intro i u v hu hv
    have hsub : forest i ⊆ E := fun {_} hh =>
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,allP i,hh⟩)
    exact ((forest_spec i).2.1 hu |>.keepMore hsub |>.reverse).trans
      ((forest_spec i).2.1 hv |>.keepMore hsub)
  · intro i j he
    rcases hPairs he with hh | hh
    · exact hadj he hh
    · obtain ⟨v,u,hv,hu,he'⟩ := hadj (H.symm he) hh
      exact ⟨u,v,hu,hv,(keepEdges G E).symm he'⟩

end ErdosPosa
