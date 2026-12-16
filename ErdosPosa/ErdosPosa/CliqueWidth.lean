module
public import ErdosPosa.Localization
public import ErdosPosa.MinorWidth
public import ErdosPosa.Routes

@[expose] public section
namespace ErdosPosa

private theorem least_cost {A : Type} (good : A → Prop) (cost : A → Nat)
    (existsGood : ∃ a, good a) :
    ∃ a, good a ∧ ∀ b, good b → cost a ≤ cost b := by
  classical
  obtain ⟨a,ha⟩ := existsGood
  have H (n : Nat) : (∃ a, good a ∧ cost a ≤ n) →
      ∃ a, good a ∧ ∀ b, good b → cost a ≤ cost b := by
    induction n with
    | zero =>
      rintro ⟨a,ha,hc⟩
      exact ⟨a,ha,fun b _ => by omega⟩
    | succ n ih =>
      intro existsBounded
      by_cases hasSmaller : ∃ a, good a ∧ cost a ≤ n
      · exact ih hasSmaller
      · obtain ⟨a,ha,hc⟩ := existsBounded
        refine ⟨a,ha,fun b hb => ?_⟩
        have h := Nat.lt_of_not_ge (fun h => hasSmaller ⟨b,hb,h⟩)
        omega
  exact H (cost a) ⟨a,ha,Nat.le_refl _⟩

/-- The Helly property of nonempty connected node sets in a finite tree.
For a proof by contradiction, minimize an oriented edge-side containing
one of the sets and not its outside endpoint. At the inside endpoint,
choose another set avoiding that endpoint. Their intersection forces the
new oriented edge-side to be strictly smaller. -/
theorem tree_subtree_helly {I A : Type} (T : Graph I) (nodes : List I)
    (root : I) (hNodes : ∀ x, x ∈ nodes) (conn : Connected T)
    (acyc : ∀ {i j}, T.adj i j → ¬Reach (deleteTreeEdge T i j) allVertices i j)
    (F : A → Region I) (nonempty : ∀ a, ∃ x, F a x)
    (connected : ∀ a x y, F a x → F a y → Reach T (F a) x y)
    (pairwise : ∀ a b, ∃ x, F a x ∧ F b x) :
    ∃ x, ∀ a, F a x := by
  classical
  by_cases hall : ∃ x, ∀ a, F a x
  · exact hall
  have havoid (x : I) : ∃ a, ¬F a x := by
    by_cases h : ∃ a, ¬F a x
    · exact h
    · exact False.elim (hall ⟨x,fun a => Classical.byContradiction (fun ha => h ⟨a,ha⟩)⟩)
  let Good (xy : I × I) :=
    T.adj xy.1 xy.2 ∧ ∃ a, ∀ z, F a z → TreeSide T xy.1 xy.2 z
  have goodAt (x : I) : ∃ y, Good (x,y) := by
    obtain ⟨a,ha⟩ := havoid x
    obtain ⟨v,hv⟩ := nonempty a
    have hne : v ≠ x := fun h => ha (h ▸ hv)
    obtain ⟨y,hxy,hy⟩ := (treeSide_neighbor (conn x v)).resolve_left hne
    exact ⟨y,hxy,a,fun z hz => hy.trans
      ((connected a v z hv hz).mono (fun {_} ht he => ha (he ▸ ht)))⟩
  obtain ⟨⟨x,y⟩,⟨hxy,a,ha⟩,hmin⟩ :=
    least_cost Good (fun p => (selectVertices (TreeSide T p.1 p.2) nodes).length)
      (by obtain ⟨y,hy⟩ := goodAt root; exact ⟨(root,y),hy⟩)
  obtain ⟨z,gy⟩ := goodAt y
  obtain ⟨hyz,b,hb⟩ := gy
  obtain ⟨v,hvA,hvB⟩ := pairwise a b
  have hs (u : I) (hu : TreeSide T y z u) : TreeSide T x y u := by
    have hyx : x ≠ y := fun eq => T.loopless y (eq ▸ hxy)
    rcases treeSide_cover hyx (conn x u) with h | h
    · exact h
    · have hc : TreeSide T y x v := h.trans (hu.reverse.trans (hb v hvB))
      exact False.elim (treeSide_disjoint acyc hxy (ha v hvA) hc)
  have hstrict := selectVertices_length_lt
    (xs := nodes) (P := TreeSide T y z) (Q := TreeSide T x y)
    (fun u _ => hs u) (hNodes y)
    (show TreeSide T x y y from .refl (fun eq => T.loopless x (eq ▸ hxy)))
    (fun p => p.target rfl)
  exact False.elim (Nat.not_lt_of_ge (hmin (y,z) ⟨hyz,b,hb⟩) hstrict)

/-- Any clique in an induced graph is contained in a single bag. -/
theorem TreeDecomposition.clique_in_bag {V A : Type} {G : Graph V}
    {R : Region V} {w : Nat} (d : TreeDecomposition G R w)
    (clique : A → V) (within : ∀ a, R (clique a))
    (adjacent : ∀ a b, a ≠ b → G.adj (clique a) (clique b)) :
    ∃ i, ∀ a, clique a ∈ d.bag i := by
  classical
  apply tree_subtree_helly d.tree
    (List.finRange (d.order+1)) ⟨0,Nat.zero_lt_succ _⟩
    List.mem_finRange d.connected (fun h => d.acyclic h)
    (fun a i => clique a ∈ d.bag i)
    (fun a => d.covers (within a)) (fun a => d.trace (clique a))
  intro a b
  by_cases h : a = b
  · subst b
    obtain ⟨i,hi⟩ := d.covers (within a)
    exact ⟨i,hi,hi⟩
  · exact d.edge_covered (within a) (within b) (adjacent a b h)

/-- A clique minor of order t rules out bag size less than t. -/
theorem clique_minor_bag_bound {V : Type} {G : Graph V} {R : Region V}
    {w t : Nat} (d : TreeDecomposition G R w) (M : Model (completeGraph (Fin t)) G)
    (within : M.In R) : t ≤ w := by
  let d' := d.minor M within
  obtain ⟨i,hi⟩ := d'.clique_in_bag id (fun _ => trivial) (fun _ _ h => h)
  have hle := (List.nodup_finRange t).length_le_of_subset (fun a _ => hi a)
  rw [List.length_finRange] at hle
  exact Nat.le_trans hle (d'.bound i)

/-- The routed clique certificate produced in Section 2 gives the claimed
width obstruction in every region supporting its model. -/
theorem CliqueRoutes.bag_bound {V E : Type} {G : Graph V} {R : Region V}
    {w t : Nat} (routes : CliqueRoutes (I := Fin t) G E)
    (d : TreeDecomposition G R w) (hr : routes.model.In R) : t ≤ w :=
  clique_minor_bag_bound d routes.model hr


/-- A nonempty finite family of tree subtrees has a simplicial member:
some node of that member belongs to every member meeting it. -/
theorem tree_simplicial_subtree {I A : Type} (T : Graph I) (nodes : List I)
    (root : I) (hNodes : ∀ x, x ∈ nodes) (a0 : A) (conn : Connected T)
    (acyc : ∀ {i j}, T.adj i j → ¬Reach (deleteTreeEdge T i j) allVertices i j)
    (F : A → Region I) (nonempty : ∀ a, ∃ x, F a x)
    (connected : ∀ a x y, F a x → F a y → Reach T (F a) x y) :
    ∃ a x, F a x ∧ ∀ b, (∃ z, F a z ∧ F b z) → F b x := by
  classical
  let Good (xy : I × I) :=
    T.adj xy.1 xy.2 ∧ ∃ a, ∀ z, F a z → TreeSide T xy.1 xy.2 z
  have goodFrom (a : A) (x : I) (ha : ¬F a x) :
      ∃ y, T.adj x y ∧ ∀ v, F a v → TreeSide T x y v := by
    obtain ⟨v,hv⟩ := nonempty a
    have hne : v ≠ x := fun h => ha (h ▸ hv)
    obtain ⟨y,hxy,hy⟩ := (treeSide_neighbor (conn x v)).resolve_left hne
    exact ⟨y,hxy,fun z hz => hy.trans
      ((connected a v z hv hz).mono (fun {_} ht he => ha (he ▸ ht)))⟩
  by_cases hgood : ∃ xy, Good xy
  · obtain ⟨⟨x,y⟩,⟨hxy,a,ha⟩,hmin⟩ :=
      least_cost Good (fun p => (selectVertices (TreeSide T p.1 p.2) nodes).length) hgood
    have hinter (b : A) (meet : ∃ z, F a z ∧ F b z) : F b y := by
      by_cases hb : F b y
      · exact hb
      · obtain ⟨z,hyz,hz⟩ := goodFrom b y hb
        obtain ⟨v,hvA,hvB⟩ := meet
        have hs (u : I) (hu : TreeSide T y z u) : TreeSide T x y u := by
          have hyx : x ≠ y := fun eq => T.loopless y (eq ▸ hxy)
          rcases treeSide_cover hyx (conn x u) with h | h
          · exact h
          · have hc : TreeSide T y x v := h.trans (hu.reverse.trans (hz v hvB))
            exact False.elim (treeSide_disjoint acyc hxy (ha v hvA) hc)
        have hstrict := selectVertices_length_lt (xs := nodes)
          (P := TreeSide T y z) (Q := TreeSide T x y)
          (fun u _ => hs u) (hNodes y)
          (show TreeSide T x y y from .refl (fun eq => T.loopless x (eq ▸ hxy)))
          (fun p => p.target rfl)
        exact False.elim (Nat.not_lt_of_ge (hmin (y,z) ⟨hyz,b,hz⟩) hstrict)
    obtain ⟨z,hz⟩ := nonempty a
    exact ⟨a,y,hinter a ⟨z,hz,hz⟩,hinter⟩
  · have hgot (a : A) : F a root := by
      by_cases ha : F a root
      · exact ha
      · obtain ⟨y,hy,hy'⟩ := goodFrom a root ha
        exact False.elim (hgood ⟨(root,y),hy,a,hy'⟩)
    exact ⟨a0,root,hgot a0,fun b _ => hgot b⟩

/-- Some vertex of a nonempty induced region shares a bag with every
one of its surviving neighbors. -/
theorem TreeDecomposition.simplicial_bag {V : Type} {G : Graph V} {xs : List V}
    {w : Nat} (d : TreeDecomposition G (fun v => v ∈ xs) w) (hn : 0 < xs.length) :
    ∃ v ∈ xs, ∃ i, v ∈ d.bag i ∧ ∀ u ∈ xs, G.adj v u → u ∈ d.bag i := by
  let A := {v : V // v ∈ xs}
  have hne : xs ≠ [] := List.ne_nil_iff_length_pos.mpr hn
  let a0 : A := ⟨xs.head hne,List.head_mem hne⟩
  let F (a : A) (i : Fin (d.order+1)) := a.val ∈ d.bag i
  obtain ⟨a,i,hi,h⟩ := tree_simplicial_subtree d.tree
    (List.finRange (d.order+1)) ⟨0,Nat.zero_lt_succ _⟩ List.mem_finRange a0
    d.connected (fun h' => d.acyclic h') F
    (fun a => d.covers a.property) (fun a => d.trace a.val)
  exact ⟨a.val,a.property,i,hi,fun u hu he =>
    h ⟨u,hu⟩ (d.edge_covered a.property hu he)⟩

private theorem arcCount_remove_vertex {V : Type} {G : Graph V} {xs : List V}
    (hnd : xs.Nodup) (v : V) :
    arcCount G xs ≤
      arcCount G (selectVertices (fun u => u ≠ v) xs) +
        2 * (selectVertices (G.adj v) xs).length := by
  classical
  let ys := selectVertices (fun u => u ≠ v) xs
  let nb := selectVertices (G.adj v) xs
  let L := nb.map (fun u => (v,u))
  let R := nb.map (fun u => (u,v))
  have hs : graphArcs G xs ⊆ graphArcs G ys ++ L ++ R := by
    rintro ⟨a,b⟩ hm
    obtain ⟨ha,hb,he⟩ := mem_graphArcs.mp hm
    by_cases hav : a = v
    · subst a
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
        ⟨b,mem_selectVertices.mpr ⟨hb,he⟩,rfl⟩))
    · by_cases hbv : b = v
      · subst b
        exact List.mem_append_right _ (List.mem_map.mpr
          ⟨a,mem_selectVertices.mpr ⟨ha,G.symm he⟩,rfl⟩)
      · exact List.mem_append_left _ (List.mem_append_left _ (mem_graphArcs.mpr
          ⟨mem_selectVertices.mpr ⟨ha,hav⟩,mem_selectVertices.mpr ⟨hb,hbv⟩,he⟩))
  have h := (graphArcs_nodup hnd).length_le_of_subset hs
  change arcCount G xs ≤ arcCount G ys + 2*nb.length
  simpa only [L,R,List.length_append,List.length_map,arcCount,Nat.two_mul,Nat.add_assoc] using h

/-- Bag size w forces average degree at most 2(w-1), by repeatedly
removing the simplicial-bag vertex of the current induced region. -/
theorem TreeDecomposition.arcCount_bound {V : Type} {G : Graph V} {xs : List V}
    {w : Nat} (d : TreeDecomposition G (fun v => v ∈ xs) w) (hnd : xs.Nodup) :
    arcCount G xs ≤ (2*(w-1))*xs.length := by
  classical
  suffices aux : ∀ n (ys : List V), ys.length = n → ys.Nodup →
      TreeDecomposition G (fun v => v ∈ ys) w → arcCount G ys ≤ (2*(w-1))*n from
    aux _ xs rfl hnd d
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ys hyn hnd td
    by_cases hn : n = 0
    · have he : ys = [] := List.length_eq_zero_iff.mp (hyn.trans hn)
      subst ys
      simp [arcCount, graphArcs]
    · obtain ⟨v,hv,i,hbag,hne⟩ := td.simplicial_bag (by omega)
      let rest := selectVertices (fun u => u ≠ v) ys
      let nb := selectVertices (G.adj v) ys
      have hvs : (v :: nb).Nodup := List.nodup_cons.mpr
        ⟨fun hq => G.loopless v (mem_selectVertices.mp hq).2,
        (selectVertices_sublist _ _).nodup hnd⟩
      have hsub : v :: nb ⊆ td.bag i := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hbag
        · exact hne u (mem_selectVertices.mp hu).1 (mem_selectVertices.mp hu).2
      have hnb : nb.length ≤ w-1 := by
        have h := Nat.le_trans (hvs.length_le_of_subset hsub) (td.bound i)
        simp only [List.length_cons] at h
        omega
      have hlt : rest.length < n := by
        have h := selectVertices_length_lt (P := fun u => u ≠ v) (Q := allVertices)
          (fun _ _ _ => trivial) hv trivial (fun h => h rfl)
        rw [selectVertices_all (P := allVertices) (xs := ys) (fun _ _ => trivial)] at h
        exact hyn ▸ h
      have hre := ih _ hlt rest rfl ((selectVertices_sublist _ _).nodup hnd)
        (td.restrict (fun {_} h => (mem_selectVertices.mp h).1))
      have hstep := arcCount_remove_vertex (G := G) hnd v
      change arcCount G ys ≤ arcCount G rest + 2*nb.length at hstep
      calc
        _ ≤ arcCount G rest + 2*nb.length := hstep
        _ ≤ (2*(w-1))*rest.length + 2*(w-1) :=
          Nat.add_le_add hre (Nat.mul_le_mul_left _ hnb)
        _ = (2*(w-1))*(rest.length+1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- The dense optimizer itself is a width witness whenever its order is
already within the desired vertex budget. -/
theorem dense_induced_width_witness {V : Type} {G : Graph V} {xs : List V}
    {r : Nat} (hr : 0 < r) (hn : 0 < xs.length) (hnd : xs.Nodup)
    (hdense : (2*r)*xs.length ≤ arcCount G xs) :
    ¬Nonempty (TreeDecomposition G (fun v => v ∈ xs) r) := by
  rintro ⟨d⟩
  have ht := Nat.le_trans hdense (d.arcCount_bound hnd)
  have h := Nat.le_of_mul_le_mul_right ht hn
  omega

end ErdosPosa
