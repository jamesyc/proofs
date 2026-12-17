module
public import BHPT.SmallCoreWedge
public import BHPT.SmallCoreHall

@[expose] public section

/-! Degree and nonleaf ledgers of the actual graph merger.
The shared root gains exactly both incident edge stocks; all other
original vertices keep their original degrees. -/
namespace BHPT.SmallCore

theorem relabel_degree (f : Edge.Embedding v w) (G : Graph v) (x : Fin v) :
    (relabel f G).degree (f.toFun x) = G.degree x := by
  unfold Graph.degree
  change (((G.edges.map (Edge.map f)).filter _).length) = _
  rw [List.filter_map,List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro e _
  change decide (f.toFun x = (Edge.map f e).low ∨ f.toFun x = (Edge.map f e).high) =
    decide (x = e.low ∨ x = e.high)
  have same (y : Fin v) : f.toFun x=f.toFun y ↔ x=y := ⟨f.injective,congrArg f.toFun⟩
  rcases GuestEmbedding.map_endpoints f e with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · simp [lo,hi,same]
  · simp [lo,hi,same,or_comm]

theorem relabel_degree_outside (f : Edge.Embedding v w) (G : Graph v) (x : Fin w)
    (outside : x∉labels f) : (relabel f G).degree x = 0 := by
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨inGraph,flag⟩ := List.mem_filter.mp he
  have hit : x=e.low ∨ x=e.high := of_decide_eq_true flag
  have ro := relabel_image f G e inGraph
  exact outside (hit.elim (fun h => h.symm ▸ ro.1) (fun h => h.symm ▸ ro.2))

theorem wedge_degree_add (G : Graph v) (H : Graph w) (a : Fin v) (b : Fin w)
    (x : Fin (v+(w-1))) :
    (wedgeGraph G H a b).degree x =
      (relabel (wedgeLeft v w) G).degree x+(relabel (wedgeRight a b) H).degree x := by
  simp [Graph.degree,wedgeGraph,List.filter_append]

theorem wedge_degree_left (G : Graph v) (H : Graph w) (a : Fin v) (b : Fin w)
    (x : Fin v) (ne : x≠a) :
    (wedgeGraph G H a b).degree ((wedgeLeft v w).toFun x)=G.degree x := by
  have outside : (wedgeLeft v w).toFun x ∉ labels (wedgeRight a b) := fun h => ne
    ((wedgeLeft v w).injective (wedge_common a b ((mem_labels _ _).mpr ⟨x,rfl⟩) h))
  rw [wedge_degree_add,relabel_degree,relabel_degree_outside _ _ _ outside,Nat.add_zero]

theorem wedge_degree_right (G : Graph v) (H : Graph w) (a : Fin v) (b : Fin w)
    (y : Fin w) (ne : y≠b) :
    (wedgeGraph G H a b).degree ((wedgeRight a b).toFun y)=H.degree y := by
  have outside : (wedgeRight a b).toFun y ∉ labels (wedgeLeft v w) := fun h => ne
    ((wedgeRight a b).injective ((wedge_common a b h ((mem_labels _ _).mpr ⟨y,rfl⟩)).trans
      (wedge_right_anchor a b).symm))
  rw [wedge_degree_add,relabel_degree,relabel_degree_outside _ _ _ outside,Nat.zero_add]

theorem wedge_degree_root (G : Graph v) (H : Graph w) (a : Fin v) (b : Fin w) :
    (wedgeGraph G H a b).degree ((wedgeLeft v w).toFun a)=G.degree a+H.degree b := by
  rw [wedge_degree_add,relabel_degree,← wedge_right_anchor a b,relabel_degree]

private def offImage (f : Edge.Embedding v w) (a : Fin v) : List (Fin w) :=
  (Hall.without (List.finRange v) [a]).map f.toFun

private theorem offImage_nodup (f : Edge.Embedding v w) (a : Fin v) :
    (offImage f a).Nodup := List.pairwise_map.mpr
  ((Hall.without_nodup (List.nodup_finRange v)).imp (fun ne eq => ne (f.injective eq)))

private theorem mem_offImage (f : Edge.Embedding v w) (a : Fin v) (x : Fin w) :
    x∈offImage f a ↔ x∈labels f ∧ x≠f.toFun a := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    have nei : y≠a := by simpa using (Hall.mem_without.mp hy).2
    exact ⟨(mem_labels _ _).mpr ⟨y,rfl⟩,fun bad => nei (f.injective bad)⟩
  · rintro ⟨hg,ne⟩
    obtain ⟨y,rfl⟩ := (mem_labels _ _).mp hg
    refine List.mem_map.mpr ⟨y,Hall.mem_without.mpr ⟨List.mem_finRange _,?_⟩,rfl⟩
    simp only [List.mem_singleton]
    exact fun eq => ne (congrArg f.toFun eq)

private theorem original_core_split (T : Tree) (a : Fin T.order) :
    T.coreCount=(if 2≤T.graph.degree a then 1 else 0) +
      ((Hall.without (List.finRange T.order) [a]).filter fun x => decide (2≤T.graph.degree x)).length := by
  have p : ([a]++Hall.without (List.finRange T.order) [a]).Perm (List.finRange T.order) :=
    Hall.perm_without (List.nodup_finRange _) (by simp) (fun x _ => List.mem_finRange x)
  have pp := (p.filter (fun x => decide (2≤T.graph.degree x))).length_eq
  rw [List.filter_append,List.length_append] at pp
  by_cases h : 2≤T.graph.degree a <;> simpa [Tree.coreCount,h] using pp.symm

/-- The two removed copies of the roots and the single new root
are charged exactly, including isolated or one-edge original guests. -/
theorem wedge_core_count (T U : Tree) (a : Fin T.order) (b : Fin U.order) :
    (wedgeTree T U a b).coreCount +
      (if 2≤T.graph.degree a then 1 else 0) +
      (if 2≤U.graph.degree b then 1 else 0) =
    T.coreCount+U.coreCount+(if 2≤T.graph.degree a+U.graph.degree b then 1 else 0) := by
  let f := wedgeLeft T.order U.order
  let g := wedgeRight a b
  let c := f.toFun a
  let L := offImage f a
  let R := offImage g b
  have root_eq : g.toFun b = c := wedge_right_anchor a b
  have lhs : (c::(L++R)).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,List.nodup_append.mpr ⟨offImage_nodup _ _,offImage_nodup _ _,?_⟩⟩
    · intro hc
      rcases List.mem_append.mp hc with h | h
      · exact ((mem_offImage _ _ _).mp h).2 rfl
      · exact ((mem_offImage _ _ _).mp h).2 root_eq.symm
    · intro x hx y hy eq
      subst y
      have l := (mem_offImage f a x).mp hx
      have r := (mem_offImage g b x).mp hy
      exact l.2 (wedge_common a b l.1 r.1)
  have whole : (c::L++R).Perm (List.finRange (T.order+(U.order-1))) := by
    apply (List.perm_ext_iff_of_nodup lhs (List.nodup_finRange _)).mpr
    intro x
    refine ⟨fun _ => List.mem_finRange _,fun _ => ?_⟩
    by_cases h : x=c
    · exact List.mem_cons.mpr (.inl h)
    rcases wedge_covers a b x with lf | rt
    · exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl
        ((mem_offImage f a x).mpr ⟨lf,h⟩))))
    · exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr
        ((mem_offImage g b x).mpr ⟨rt,fun eq => h (eq.trans root_eq)⟩))))
  let d := (wedgeTree T U a b).graph.degree
  let pay : Fin (T.order+(U.order-1))→Bool := fun x => decide (2≤d x)
  have joined := (whole.filter pay).length_eq
  have point : d c = T.graph.degree a+U.graph.degree b := wedge_degree_root _ _ _ _
  have leftCount : (L.filter pay).length =
      ((Hall.without (List.finRange T.order) [a]).filter
        (fun x => decide (2≤T.graph.degree x))).length := by
    change ((((Hall.without (List.finRange T.order) [a]).map f.toFun).filter pay).length) = _
    rw [List.filter_map,List.length_map]
    apply congrArg List.length
    apply List.filter_congr
    intro x hx
    have ne : x≠a := by simpa using (Hall.mem_without.mp hx).2
    change decide (2≤d (f.toFun x))=_
    have step : d (f.toFun x)=T.graph.degree x := wedge_degree_left _ _ a b x ne
    rw [step]
  have rightCount : (R.filter pay).length =
      ((Hall.without (List.finRange U.order) [b]).filter
        (fun x => decide (2≤U.graph.degree x))).length := by
    change ((((Hall.without (List.finRange U.order) [b]).map g.toFun).filter pay).length) = _
    rw [List.filter_map,List.length_map]
    apply congrArg List.length
    apply List.filter_congr
    intro y hy
    have ne : y≠b := by simpa using (Hall.mem_without.mp hy).2
    change decide (2≤d (g.toFun y))=_
    have step : d (g.toFun y)=U.graph.degree y := wedge_degree_right _ _ a b y ne
    rw [step]
  have lc := original_core_split T a
  have rc := original_core_split U b
  change ((([c]++(L++R)).filter pay).length)=(wedgeTree T U a b).coreCount at joined
  rw [List.filter_append,List.filter_append,List.length_append,List.length_append,
    leftCount,rightCount] at joined
  by_cases h : 2≤T.graph.degree a+U.graph.degree b
  · have h' : ([c].filter pay).length=1 := by simp [pay,point,h]
    rw [h'] at joined
    rw [ite_eq_left h]
    omega
  · have h' : ([c].filter pay).length=0 := by simp [pay,point,h]
    rw [h'] at joined
    rw [ite_eq_right h]
    omega

/-- An active merger selects a nonleaf whenever the original guest has
one. For a star edge or isolated guest any root is legal. -/
def CoreSite (T : Tree) (a : Fin T.order) : Prop :=
  0<T.coreCount → 2≤T.graph.degree a

theorem core_site_exists (T : Tree) : ∃ a, CoreSite T a := by
  by_cases h : T.coreLabels=[]
  · refine ⟨⟨0,T.nonempty⟩,fun positive => ?_⟩
    change 0<T.coreLabels.length at positive
    simp [h] at positive
  · obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨a,fun _ => (T.mem_coreLabels a).mp ha⟩

theorem core_excess_wedge (T U : Tree) (a : Fin T.order) (b : Fin U.order)
    (asite : CoreSite T a) (bsite : CoreSite U b) :
    (wedgeTree T U a b).coreExcess=T.coreExcess+U.coreExcess := by
  have count := wedge_core_count T U a b
  have activeRoot (V : Tree) (x : Fin V.order) (site : CoreSite V x) :
      2≤V.graph.degree x ↔ 0<V.coreCount := by
    refine ⟨fun h => ?_,site⟩
    exact List.length_pos_of_mem ((V.mem_coreLabels x).mpr h)
  have al := activeRoot T a asite
  have bu := activeRoot U b bsite
  unfold Tree.coreExcess
  by_cases ah : 2≤T.graph.degree a <;> by_cases bh : 2≤U.graph.degree b
  · have both : 2≤T.graph.degree a+U.graph.degree b := by omega
    have ap := al.mp ah
    have bp := bu.mp bh
    simp only [ite_eq_left ah,ite_eq_left bh,ite_eq_left both] at count
    omega
  · have both : 2≤T.graph.degree a+U.graph.degree b := by omega
    have ap := al.mp ah
    have bp : ¬0<U.coreCount := fun h => bh (bu.mpr h)
    simp only [ite_eq_left ah,ite_eq_right bh,ite_eq_left both] at count
    omega
  · have both : 2≤T.graph.degree a+U.graph.degree b := by omega
    have ap : ¬0<T.coreCount := fun h => ah (al.mpr h)
    have bp := bu.mp bh
    simp only [ite_eq_right ah,ite_eq_left bh,ite_eq_left both] at count
    omega
  · have ap : ¬0<T.coreCount := fun h => ah (al.mpr h)
    have bp : ¬0<U.coreCount := fun h => bh (bu.mpr h)
    simp only [ite_eq_right ah,ite_eq_right bh] at count
    split at count <;> omega

end BHPT.SmallCore
