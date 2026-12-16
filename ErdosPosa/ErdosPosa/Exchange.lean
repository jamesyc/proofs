module
public import ErdosPosa.Localization

@[expose] public section
namespace ErdosPosa

def componentAt {V : Type} (G : Graph V) (R : Region V) (x : V) : Region V :=
  fun y => Reach G R x y

theorem Reach.inComponent {V : Type} {G : Graph V} {R : Region V} {x y : V}
    (p : Reach G R x y) : Reach G (componentAt G R x) x y := by
  induction p with
  | refl hx => exact .refl (.refl hx)
  | step prev he hy ih => exact ih.step he (prev.step he hy)

/-- The external open neighbourhood relative to the currently active region. -/
def BoundaryIn {V : Type} (G : Graph V) (R C : Region V) (v : V) : Prop :=
  R v ∧ ¬C v ∧ ∃ u, C u ∧ G.adj u v

/-- The minimum-core invariant (1) in the local exchange argument. -/
def ValidCore {V P : Type} (H : Graph P) (G : Graph V) (R : Region V)
    (d : Nat) (B : List V) : Prop :=
  ∀ x, R x → x ∉ B →
    ¬HasModel H G (componentAt G (minusList R B) x) ∧
    ∃ N : List V, N.length ≤ d ∧
      ∀ v, BoundaryIn G R (componentAt G (minusList R B) x) v → v ∈ N

/-- The union of the old components incident with a vertex of S. -/
def Affected {V : Type} (G : Graph V) (R : Region V) (B S : List V) :
    Region V :=
  fun v => ∃ s, s ∈ S ∧ ∃ u, G.adj s u ∧ Reach G (minusList R B) u v

theorem affected_offCore {V : Type} {G : Graph V} {R : Region V}
    {B S : List V} {v : V} (hv : Affected G R B S v) : minusList R B v := by
  obtain ⟨_,_,_,_,p⟩ := hv
  exact p.target

theorem affected_step {V : Type} {G : Graph V} {R : Region V}
    {B S : List V} {u v : V} (hu : Affected G R B S u)
    (he : G.adj u v) (hv : minusList R B v) : Affected G R B S v := by
  obtain ⟨s,hs,a,ha,p⟩ := hu
  exact ⟨s,hs,a,ha,p.step he hv⟩

/-- The core vertices in the local window: S and its neighbours in the
component-completion graph on B. -/
def CoreFootprint {V : Type} (G : Graph V) (R : Region V) (B S : List V) :
    Region V :=
  fun v => v ∈ B ∧ (v ∈ S ∨ (∃ s, s ∈ S ∧ G.adj s v) ∨
    ∃ u, Affected G R B S u ∧ G.adj u v)

def ExchangeWindow {V : Type} (G : Graph V) (R : Region V) (B S W : List V) :
    Region V :=
  fun v => R v ∧ (v ∈ W ∨ Affected G R B S v)

theorem affected_free {V P : Type} {H : Graph P} {G : Graph V} {R : Region V}
    {d : Nat} {B S : List V} (hc : Connected H) (hp : Nonempty P)
    (hB : ValidCore H G R d B) : ¬HasModel H G (Affected G R B S) := by
  rintro ⟨M,hM⟩
  obtain ⟨i⟩ := hp
  obtain ⟨x,hx⟩ := M.inhabit i
  have hx' : minusList R B x := affected_offCore (hM ⟨i,hx⟩)
  apply (hB x hx'.1 hx'.2).1
  refine ⟨M, M.propagate hc (fun hu hv he => ?_) ⟨i,hx⟩ (.refl hx')⟩
  exact hu.step he (affected_offCore (hM hv))

/-- If the local window contains a model, the old affected components can
be retired by deleting the footprint. -/
theorem retire_of_window {V P : Type} {H : Graph P} {G : Graph V}
    {R : Region V} {d cost : Nat} {B S W : List V}
    (hc : Connected H) (hp : Nonempty P) (hB : ValidCore H G R d B)
    (hWB : ∀ ⦃v⦄, v ∈ W → v ∈ B)
    (hW : ∀ ⦃v⦄, CoreFootprint G R B S v → v ∈ W)
    (hsize : W.length ≤ cost)
    (hm : HasModel H G (ExchangeWindow G R B S W)) :
    Nonempty (Retirement H G R cost) := by
  classical
  obtain ⟨M,hM⟩ := hm
  refine ⟨{
    inside := Affected G R B S
    boundary := W
    size := hsize
    inside_active := fun {_} hv => (affected_offCore hv).1
    separate := fun {_} hv hw => (affected_offCore hv).2 (hWB hw)
    closed := ?_
    free := affected_free hc hp hB
    witness := M
    located := fun {_} hv => ⟨(hM hv).1, (hM hv).2.symm⟩
  }⟩
  intro u v hu hv he
  by_cases hb : v ∈ B
  · exact Or.inr (hW ⟨hb,Or.inr (Or.inr ⟨u,hu,he⟩)⟩)
  · exact Or.inl (affected_step hu he ⟨hv,hb⟩)

/-- A certificate returned by pruning a decomposition of the window:
each surviving component has at most t marked vertices from W. -/
def WindowQuota {V : Type} (G : Graph V) (R : Region V) (B S W Z : List V)
    (t : Nat) : Prop :=
  ∀ x, minusList (ExchangeWindow G R B S W) Z x →
    ∃ A : List V, A.length ≤ t ∧ ∀ v, v ∈ W →
      Reach G (minusList (ExchangeWindow G R B S W) Z) x v → v ∈ A

/-- The structural part of §4.3: replace S by Z, preserving the core
invariant. The list C is B with the vertices of S removed. -/
theorem swap_core {V P : Type} {H : Graph P} {G : Graph V} {R : Region V}
    {B S C W Z : List V} {d t : Nat}
    (hB : ValidCore H G R d B)
    (hparts : ∀ v, v ∈ B ↔ v ∈ C ∨ v ∈ S)
    (hWB : ∀ ⦃v⦄, v ∈ W → v ∈ B)
    (hW : ∀ ⦃v⦄, CoreFootprint G R B S v → v ∈ W)
    (hZ : ∀ ⦃v⦄, v ∈ Z → ExchangeWindow G R B S W v)
    (hfree : ¬HasModel H G (ExchangeWindow G R B S W))
    (hquota : WindowQuota G R B S W Z t)
    (hbudget : t + Z.length ≤ d) :
    ValidCore H G R d (C ++ Z) := by
  classical
  let I := ExchangeWindow G R B S W
  let New := minusList R (C ++ Z)
  let Old := minusList R B
  have hparts' : ∀ v, v ∈ S → v ∈ B := fun v h => (hparts v).mpr (Or.inr h)
  have block : ∀ {u v}, New u → I u → R v → G.adj u v → I v := by
    intro u v hu hi hv he
    refine ⟨hv,?_⟩
    rcases hi.2 with hwu | hau
    · have hb : u ∈ B := hWB hwu
      obtain hcu | hsu := (hparts u).mp hb
      · exact False.elim (hu.2 (List.mem_append_left Z hcu))
      · by_cases hb' : v ∈ B
        · exact Or.inl (hW ⟨hb',Or.inr (Or.inl ⟨u,hsu,he⟩)⟩)
        · exact Or.inr ⟨u,hsu,v,he,.refl ⟨hv,hb'⟩⟩
    · by_cases hb' : v ∈ B
      · exact Or.inl (hW ⟨hb',Or.inr (Or.inr ⟨u,hau,he⟩)⟩)
      · exact Or.inr (affected_step hau he ⟨hv,hb'⟩)
  intro x hx hx'
  have hxNew : New x := ⟨hx,hx'⟩
  have follow : ∀ {u v}, New u ∧ I u → New v → G.adj u v → New v ∧ I v :=
    fun hh hv e => ⟨hv,block hh.1 hh.2 hv.1 e⟩
  by_cases hxi : I x
  · have inside : ∀ ⦃v⦄, Reach G New x v → I v :=
      fun {_} p => (p.preserve ⟨hxNew,hxi⟩ follow).2
    refine ⟨fun ⟨M,hM⟩ => hfree ⟨M,fun {_} hv => inside (hM hv)⟩, ?_⟩
    have hxq : minusList I Z x :=
      ⟨hxi, fun hz => hx' (List.mem_append_right C hz)⟩
    obtain ⟨A,hA,hmark⟩ := hquota x hxq
    refine ⟨A ++ Z, by rw [List.length_append]; omega, ?_⟩
    intro v hv
    change R v ∧ ¬Reach G New x v ∧ ∃ u, Reach G New x u ∧ G.adj u v at hv
    by_cases hz : v ∈ Z
    · exact List.mem_append_right A hz
    obtain ⟨u,p,he⟩ := hv.2.2
    have hvi : I v := block p.target (inside p) hv.1 he
    have hw : v ∈ W := by
      rcases hvi.2 with hh | ha
      · exact hh
      · apply False.elim
        apply hv.2.1
        apply p.step he
        refine ⟨hv.1,?_⟩
        intro hc
        rcases List.mem_append.mp hc with hc | hz'
        · exact (affected_offCore ha).2 ((hparts v).mpr (Or.inl hc))
        · exact hz hz'
    have pq : Reach G (minusList I Z) x u :=
      p.inComponent.mono (fun {_} q =>
        ⟨inside q, fun hh => q.target.2 (List.mem_append_right C hh)⟩)
    exact List.mem_append_left Z (hmark v hw (pq.step he ⟨hvi,hz⟩))
  · have outsideNew : ∀ ⦃v⦄, Reach G New x v → ¬I v :=
      fun {_} p hi => hxi ((p.reverse.preserve ⟨p.target,hi⟩ follow).2)
    have newToOld : ∀ ⦃v⦄, Reach G New x v → Reach G Old x v := by
      intro v p
      apply p.inComponent.mono
      intro y q
      refine ⟨q.target.1,?_⟩
      intro hb
      rcases (hparts y).mp hb with hc | hs
      · exact q.target.2 (List.mem_append_left Z hc)
      · exact outsideNew q ⟨q.target.1, Or.inl (hW ⟨hparts' y hs,Or.inl hs⟩)⟩
    have outsideOld : ∀ ⦃v⦄, Reach G Old x v → ¬I v := by
      intro v p hi
      rcases hi.2 with hw | ha
      · exact p.target.2 (hWB hw)
      · exact hxi ⟨hx,Or.inr
          (p.reverse.preserve ha (fun hu hv e => affected_step hu e hv))⟩
    have oldToNew : ∀ ⦃v⦄, Reach G Old x v → Reach G New x v := by
      intro v p
      apply p.inComponent.mono
      intro y q
      refine ⟨q.target.1,?_⟩
      intro hh
      rcases List.mem_append.mp hh with hc | hz
      · exact q.target.2 ((hparts y).mpr (Or.inl hc))
      · exact outsideOld q (hZ hz)
    have hxOld := (newToOld (Reach.refl hxNew)).source
    obtain ⟨hf,N,hN,hboundary⟩ := hB x hxOld.1 hxOld.2
    refine ⟨fun ⟨M,hM⟩ => hf ⟨M,fun {_} hv => newToOld (hM hv)⟩, N,hN,?_⟩
    intro v hv
    obtain ⟨u,hu,he⟩ := hv.2.2
    exact hboundary v ⟨hv.1,fun p => hv.2.1 (oldToNew p),u,newToOld hu,he⟩

/-- Minimality contradicts a strictly cheaper exchange. No probability or
decomposition hypothesis is needed for this deduction. -/
theorem exchange_impossible {V P : Type} {H : Graph P} {G : Graph V} {R : Region V}
    {B S C W Z : List V} {d t : Nat}
    (hB : ValidCore H G R d B)
    (hmin : ∀ A : List V, ValidCore H G R d A → B.length ≤ A.length)
    (hparts : ∀ v, v ∈ B ↔ v ∈ C ∨ v ∈ S)
    (hpartsSize : C.length + S.length ≤ B.length)
    (hWB : ∀ ⦃v⦄, v ∈ W → v ∈ B)
    (hW : ∀ ⦃v⦄, CoreFootprint G R B S v → v ∈ W)
    (hZ : ∀ ⦃v⦄, v ∈ Z → ExchangeWindow G R B S W v)
    (hfree : ¬HasModel H G (ExchangeWindow G R B S W))
    (hquota : WindowQuota G R B S W Z t)
    (hbudget : t + Z.length ≤ d)
    (hsave : Z.length < S.length) : False := by
  have h := hmin (C ++ Z) (swap_core hB hparts hWB hW hZ hfree hquota hbudget)
  rw [List.length_append] at h
  omega


/-- Deleting the selected bags, retaining only vertices of the active region. -/
noncomputable def TreeDecomposition.bagDeletion {V : Type} {G : Graph V}
    {I : Region V} {b : Nat} (D : TreeDecomposition G I b)
    (nodes : List (Fin (D.order+1))) : List V := by
  classical
  exact (nodes.flatMap D.bag).filter (fun v => decide (I v))

theorem TreeDecomposition.bagDeletion_mem {V : Type} {G : Graph V}
    {I : Region V} {b : Nat} (D : TreeDecomposition G I b)
    {nodes : List (Fin (D.order+1))} {v : V} :
    v ∈ D.bagDeletion nodes ↔ I v ∧ ∃ a, a ∈ nodes ∧ v ∈ D.bag a := by
  classical
  simp [TreeDecomposition.bagDeletion, and_comm]

theorem flatMap_length_bound {A V : Type} (xs : List A) (f : A → List V)
    (n : Nat) (h : ∀ x ∈ xs, (f x).length ≤ n) :
    (xs.flatMap f).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem TreeDecomposition.bagDeletion_size {V : Type} {G : Graph V}
    {I : Region V} {b : Nat} (D : TreeDecomposition G I b)
    (nodes : List (Fin (D.order+1))) :
    (D.bagDeletion nodes).length ≤ nodes.length*b := by
  classical
  unfold TreeDecomposition.bagDeletion
  exact Nat.le_trans (List.length_filter_le _ _) (flatMap_length_bound nodes _ _ (fun a _ => D.bound a))

/-- A graph path avoiding the deleted bags gives a path in the surviving
decomposition tree from every bag of its first vertex to every bag of its last. -/
theorem TreeDecomposition.trace_after_bagDeletion {V : Type} {G : Graph V}
    {I : Region V} {b : Nat} (D : TreeDecomposition G I b)
    {nodes : List (Fin (D.order+1))} {x y : V}
    (p : Reach G (minusList I (D.bagDeletion nodes)) x y)
    {a z : Fin (D.order+1)} (ha : x ∈ D.bag a) (hz : y ∈ D.bag z) :
    Reach D.tree (fun i => i ∉ nodes) a z := by
  have safe : ∀ {v i}, minusList I (D.bagDeletion nodes) v →
      v ∈ D.bag i → i ∉ nodes := by
    intro v i hv hvi hn
    exact hv.2 (D.bagDeletion_mem.mpr ⟨hv.1,i,hn,hvi⟩)
  induction p generalizing z with
  | refl hx =>
    exact (D.trace x a z ha hz).mono (fun {_} hv => safe hx hv)
  | @step u v prev he hv ih =>
    obtain ⟨i,hu',hv'⟩ := D.edge_covered prev.target.1 hv.1 he
    exact (ih hu').trans ((D.trace v i z hv' hz).mono (fun {_} hv'' => safe hv hv''))

/-- The exact weight of a surviving tree component, for a list of marked
vertices W and a chosen bag per vertex. -/
noncomputable def TreeDecomposition.markedVertices {V : Type} {G : Graph V}
    {I : Region V} {b : Nat} (D : TreeDecomposition G I b)
    (W : List V) (mark : V → Fin (D.order+1)) (nodes : List (Fin (D.order+1)))
    (a : Fin (D.order+1)) : List V := by
  classical
  exact W.filter (fun v => decide (Reach D.tree (fun q => q ∉ nodes) a (mark v)))

theorem TreeDecomposition.mem_markedVertices {V : Type} {G : Graph V}
    {I : Region V} {b : Nat} (D : TreeDecomposition G I b)
    {W : List V} {mark : V → Fin (D.order+1)} {nodes : List (Fin (D.order+1))}
    {a : Fin (D.order+1)} {v : V} :
    v ∈ D.markedVertices W mark nodes a ↔
      v ∈ W ∧ Reach D.tree (fun q => q ∉ nodes) a (mark v) := by
  classical
  simp [TreeDecomposition.markedVertices]

/-- Converts the pruning bound on tree-side weights into the required
bound on surviving terminal vertices adjacent to a new component. -/
theorem quota_of_pruned_decomposition {V : Type} {G : Graph V} {R : Region V}
    {B S W : List V} {b t : Nat}
    (D : TreeDecomposition G (ExchangeWindow G R B S W) b)
    (mark : V → Fin (D.order+1))
    (hmark : ∀ v ∈ W, ExchangeWindow G R B S W v → v ∈ D.bag (mark v))
    (nodes : List (Fin (D.order+1)))
    (hprune : ∀ a ∉ nodes, (D.markedVertices W mark nodes a).length ≤ t) :
    WindowQuota G R B S W (D.bagDeletion nodes) t := by
  intro x hx
  obtain ⟨a,ha⟩ := D.covers hx.1
  have ha' : a ∉ nodes := fun hh => hx.2 (D.bagDeletion_mem.mpr ⟨hx.1,a,hh,ha⟩)
  refine ⟨D.markedVertices W mark nodes a,hprune a ha',?_⟩
  intro v hw p
  exact D.mem_markedVertices.mpr ⟨hw,D.trace_after_bagDeletion p ha (hmark v hw p.target.1)⟩

/-- Every formal feasible core can be minimized using well-foundedness of
its list length. -/
theorem min_core_exists {V P : Type} {H : Graph P} {G : Graph V} {R : Region V}
    {d : Nat} (U : List V) (hU : ∀ v, R v → v ∈ U) :
    ∃ B : List V, ValidCore H G R d B ∧
      (∀ C : List V, ValidCore H G R d C → B.length ≤ C.length) := by
  classical
  have found : ∀ n : Nat, (∃ B : List V, ValidCore H G R d B ∧ B.length = n) →
      ∃ B : List V, ValidCore H G R d B ∧
        (∀ C : List V, ValidCore H G R d C → B.length ≤ C.length) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rintro ⟨B,hB,hn⟩
      by_cases h : ∃ C : List V, ValidCore H G R d C ∧ C.length < n
      · obtain ⟨C,hC,hlen⟩ := h
        exact ih C.length hlen ⟨C,hC,rfl⟩
      · exact ⟨B,hB,fun C hC => by
          rw [hn]
          exact Nat.le_of_not_gt (fun hh => h ⟨C,hC,hh⟩)⟩
  exact found U.length ⟨U,fun v hv hn => False.elim (hn (hU v hv)),rfl⟩

/-- Partition B into a sublist S and its list complement, with exact sizes.
Nodup is required only for the selected sublist. -/
theorem split_core {V : Type} {B S : List V} (hS : S.Nodup) (hSB : S ⊆ B) :
    ∃ C : List V, (∀ v, v ∈ B ↔ v ∈ C ∨ v ∈ S) ∧
      C.length + S.length ≤ B.length := by
  classical
  let p : V → Bool := fun v => decide (v ∈ S)
  refine ⟨B.filter (fun v => !(p v)),?_,?_⟩
  · intro v
    simp only [List.mem_filter, p, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · intro hb
      by_cases hs : v ∈ S
      · exact Or.inr hs
      · exact Or.inl ⟨hb,hs⟩
    · exact fun h => h.elim And.left (fun hv => hSB hv)
  · have hlen : S.length ≤ (B.filter p).length :=
      hS.length_le_of_subset (fun {_} hv => List.mem_filter.mpr ⟨hSB hv,by simpa [p]⟩)
    have heq := List.length_eq_countP_add_countP p (l := B)
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at heq
    have hsame : (fun v => decide (¬p v = true)) = (fun v => !(p v)) := by
      funext v
      cases p v <;> rfl
    rw [hsame] at heq
    omega


private theorem filter_parts {A : Type} (xs : List A) (p : A → Bool) :
    xs.length = (xs.filter p).length + (xs.filter (fun v => !(p v))).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [h] <;> omega

noncomputable def neighborsIn {A : Type} (K : Graph A) (xs : List A) (a : A) :
    List A := by
  classical
  exact xs.filter (fun x => decide (K.adj a x))

theorem mem_neighborsIn {A : Type} {K : Graph A} {xs : List A} {a x : A} :
    x ∈ neighborsIn K xs a ↔ x ∈ xs ∧ K.adj a x := by
  classical
  simp [neighborsIn]

/-- A degeneracy order records which vertices are later in the list. -/
inductive LowLater {A : Type} (K : Graph A) (q : Nat) : List A → Prop where
  | nil : LowLater K q []
  | cons {x : A} {xs : List A} :
      (neighborsIn K xs x).length ≤ q → LowLater K q xs → LowLater K q (x :: xs)

private theorem neighbor_length_mono {A : Type} {K : Graph A} {xs ys : List A}
    {a : A} (hxs : xs.Nodup) (h : xs ⊆ ys) :
    (neighborsIn K xs a).length ≤ (neighborsIn K ys a).length := by
  classical
  have hn : (neighborsIn K xs a).Nodup := by
    unfold neighborsIn
    exact List.filter_sublist.nodup hxs
  exact hn.length_le_of_subset (fun {_} hx => by
    obtain ⟨hh,he⟩ := mem_neighborsIn.mp hx
    exact mem_neighborsIn.mpr ⟨h hh,he⟩)

/-- The step from the degree bound on every induced subgraph to a
degeneracy ordering is checked independently of how those degrees were bounded. -/
theorem exists_lowLater {A : Type} {K : Graph A} {q : Nat} (xs : List A)
    (hxs : xs.Nodup)
    (hlow : ∀ ys : List A, ys.Nodup → ys ⊆ xs → ys ≠ [] →
      ∃ a ∈ ys, (neighborsIn K ys a).length ≤ q) :
    ∃ ys : List A, ys.Perm xs ∧ LowLater K q ys := by
  classical
  have aux : ∀ n (zs : List A), zs.length = n → zs.Nodup → zs ⊆ xs →
      ∃ ys : List A, ys.Perm zs ∧ LowLater K q ys := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro zs hn hzn hs
      by_cases hnil : zs = []
      · subst zs
        exact ⟨[],List.Perm.refl [],.nil⟩
      · obtain ⟨a,ha,hdeg⟩ := hlow zs hzn hs hnil
        let r := zs.erase a
        have hr : r.length + 1 = zs.length := by
          unfold r
          have hp := List.length_pos_of_mem ha
          rw [List.length_erase_of_mem ha]
          omega
        have hsub : r ⊆ zs := List.erase_subset
        obtain ⟨tail,hperm,hl⟩ := ih r.length (by omega) r rfl
          (List.erase_sublist.nodup hzn) (fun {_} hv => hs (hsub hv))
        have hre : (a :: r).Perm zs := (List.perm_cons_erase ha).symm
        refine ⟨a :: tail, (hperm.cons a).trans hre,.cons ?_ hl⟩
        have htail : tail ⊆ zs := fun {_} hv => hsub (hperm.mem_iff.mp hv)
        exact Nat.le_trans (neighbor_length_mono (hperm.nodup_iff.mpr
          (List.erase_sublist.nodup hzn)) htail) hdeg
  exact aux xs.length xs rfl hxs (fun {_} h => h)

theorem const_mul_length_le_sum {A : Type} (xs : List A) (deg : A → Nat)
    (q : Nat) (h : ∀ x ∈ xs, q ≤ deg x) :
    xs.length*q ≤ (xs.map deg).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem exists_low_degree {A : Type} (K : Graph A) (xs : List A) (q : Nat)
    (hm : (xs.map (fun a => (neighborsIn K xs a).length)).sum < xs.length*(q+1)) :
    ∃ a ∈ xs, (neighborsIn K xs a).length ≤ q := by
  classical
  by_cases hh : ∃ a ∈ xs, (neighborsIn K xs a).length ≤ q
  · exact hh
  · have hu : ∀ a ∈ xs, q+1 ≤ (neighborsIn K xs a).length :=
      fun a ha => Nat.le_of_not_gt (fun h => hh ⟨a,ha,by omega⟩)
    exact False.elim ((Nat.not_lt_of_ge (const_mul_length_le_sum xs _ _ hu)) hm)

/-- Process the large centers in degeneracy order, assigning a terminal to
the first center that it sees. A large fiber sees at most q+1 centers. -/
theorem select_bundle {V A : Type} {K : Graph A} {q : Nat} {centers : List A}
    (horder : LowLater K q centers) (sees : V → A → Prop) (good : List V)
    (L : Nat)
    (hm : L*centers.length < good.length)
    (hn : ∀ v ∈ good, ∃ a ∈ centers, sees v a)
    (hclique : ∀ v ∈ good, ∀ a ∈ centers, ∀ b ∈ centers,
      sees v a → sees v b → a ≠ b → K.adj a b) :
    ∃ S : List V, ∃ region : List A,
      List.Sublist S good ∧ S.length = L ∧ region.length ≤ q+1 ∧
      ∀ v ∈ S, ∀ a ∈ centers, sees v a → a ∈ region := by
  classical
  induction horder generalizing good with
  | nil =>
    have hpos : 0 < good.length := by simpa using hm
    obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp hpos
    obtain ⟨a,ha,_⟩ := hn x hx
    exact False.elim (List.not_mem_nil ha)
  | @cons a tail hdeg htl ih =>
    let p : V → Bool := fun v => decide (sees v a)
    let hit := good.filter p
    let miss := good.filter (fun v => !(p v))
    have hpart : good.length = hit.length + miss.length := filter_parts good p
    by_cases hlarge : L ≤ hit.length
    · let S := hit.take L
      refine ⟨S, a :: neighborsIn K tail a,
        (List.take_sublist _ _).trans List.filter_sublist, List.length_take_of_le hlarge,
        by simp [hdeg], ?_⟩
      intro v hv b hb hsee
      have hhv := List.mem_filter.mp (List.mem_of_mem_take hv)
      have haa : sees v a := by simpa [p] using hhv.2
      by_cases heq : a = b
      · simp [heq]
      · have hbt : b ∈ tail := (List.mem_cons.mp hb).resolve_left (Ne.symm heq)
        exact List.mem_cons_of_mem _ (mem_neighborsIn.mpr ⟨hbt,
          hclique v hhv.1 a (List.mem_cons_self ..) b hb haa hsee heq⟩)
    · have hm' : L * tail.length < miss.length := by
        simp only [List.length_cons,Nat.mul_succ] at hm
        omega
      have hmiss : ∀ v ∈ miss, v ∈ good ∧ ¬sees v a := by
        intro v hv
        simpa [miss,p] using hv
      have hn' : ∀ v ∈ miss, ∃ b ∈ tail, sees v b := by
        intro v hv
        have hg := hmiss v hv
        obtain ⟨b,hb,hs⟩ := hn v hg.1
        rcases List.mem_cons.mp hb with he | ht
        · exact False.elim (hg.2 (he ▸ hs))
        · exact ⟨b,ht,hs⟩
      obtain ⟨S,region,hS,hLen,hreg,hCov⟩ := ih miss hm' hn' (by
        intro v hv i hi j hj
        exact hclique v (hmiss v hv).1 i (List.mem_cons_of_mem _ hi)
          j (List.mem_cons_of_mem _ hj))
      refine ⟨S,region,hS.trans List.filter_sublist,hLen,hreg,?_⟩
      intro v hv b hb hsee
      rcases List.mem_cons.mp hb with he | ht
      · exact False.elim ((hmiss v (hS.subset hv)).2 (he ▸ hsee))
      · exact hCov v hv b ht hsee

/-- The local incidence grouping yields a footprint list of the announced
size. The hypothesis 'cover' records the two kinds of adjacency to S:
direct or through a small center, and through a large center. -/
theorem footprint_bound {V A : Type} {G : Graph V} {R : Region V}
    {B S : List V} (L q small big : Nat) (region : List A)
    (near : V → List V) (around : A → List V)
    (hSB : S ⊆ B) (hS : S.length ≤ L) (hr : region.length ≤ q)
    (hnear : ∀ x ∈ S, (near x).length ≤ small ∧ near x ⊆ B)
    (haround : ∀ a ∈ region, (around a).length ≤ big ∧ around a ⊆ B)
    (cover : ∀ v, CoreFootprint G R B S v →
      v ∈ S ∨ (∃ x ∈ S, v ∈ near x) ∨ ∃ a ∈ region, v ∈ around a) :
    ∃ W : List V, W ⊆ B ∧ W.length ≤ L*(small+1)+q*big ∧
      ∀ v, CoreFootprint G R B S v → v ∈ W := by
  let W := S ++ S.flatMap near ++ region.flatMap around
  have h1 := flatMap_length_bound S near small (fun x hx => (hnear x hx).1)
  have h2 := flatMap_length_bound region around big (fun a ha => (haround a ha).1)
  have h1' := Nat.mul_le_mul_right small hS
  have h2' := Nat.mul_le_mul_right big hr
  refine ⟨W,?_,?_,?_⟩
  · intro v hv
    rcases List.mem_append.mp hv with hs | ha
    · rcases List.mem_append.mp hs with hs' | hn
      · exact hSB hs'
      · obtain ⟨x,hx,hv⟩ := List.mem_flatMap.mp hn
        exact (hnear x hx).2 hv
    · obtain ⟨a,ha',hv⟩ := List.mem_flatMap.mp ha
      exact (haround a ha').2 hv
  · dsimp [W]
    simp only [List.length_append,Nat.mul_succ]
    omega
  · intro v hv
    rcases cover v hv with hv' | ⟨x,hx,hv'⟩ | ⟨a,ha,hv'⟩
    · exact List.mem_append_left _ (List.mem_append_left _ hv')
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,hx,hv'⟩))
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,ha,hv'⟩)


theorem dedup_list {V : Type} (xs : List V) :
    ∃ ys : List V, List.Sublist ys xs ∧ ys.Nodup ∧ (∀ v, v ∈ xs ↔ v ∈ ys) := by
  classical
  induction xs with
  | nil => exact ⟨[],List.Sublist.refl _,by simp,fun _ => Iff.rfl⟩
  | cons x xs ih =>
    obtain ⟨ys,hsub,hnd,heq⟩ := ih
    by_cases hx : x ∈ ys
    · refine ⟨ys,hsub.cons x,hnd,?_⟩
      intro v
      simp only [List.mem_cons]
      exact ⟨fun h => h.elim (fun e => e ▸ hx) ((heq v).mp),
        fun h => Or.inr ((heq v).mpr h)⟩
    · refine ⟨x::ys,hsub.cons_cons x,List.nodup_cons.mpr ⟨hx,hnd⟩,?_⟩
      intro v
      simp only [List.mem_cons,heq v]

theorem min_nodup_core_exists {V P : Type} {H : Graph P} {G : Graph V} {R : Region V}
    {d : Nat} (U : List V) (hU : ∀ v, R v → v ∈ U) :
    ∃ B : List V, ValidCore H G R d B ∧ B.Nodup ∧
      (∀ C : List V, ValidCore H G R d C → B.length ≤ C.length) := by
  obtain ⟨B,hB,hmin⟩ := min_core_exists U hU (d := d) (H := H) (G := G)
  obtain ⟨C,hsub,hnd,heq⟩ := dedup_list B
  have hr : minusList R B = minusList R C := by
    funext v
    exact propext (by simp [minusList,heq v])
  refine ⟨C,?_,hnd,fun Q hQ => Nat.le_trans hsub.length_le (hmin Q hQ)⟩
  intro v hv hc
  have hh := hB v hv (fun hb => hc ((heq v).mp hb))
  rwa [hr] at hh

theorem sublist_sum_degree {A : Type} {xs ys : List A}
    (hsub : List.Sublist xs ys) (deg : A → Nat) :
    (xs.map deg).sum ≤ (ys.map deg).sum := by
  induction hsub with
  | slnil => simp
  | cons a _ ih => simp only [List.map_cons,List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.map_cons,List.sum_cons]; omega

private theorem markov_filter {V : Type} (xs : List V) (deg : V → Nat)
    {d m : Nat} (hd : (xs.map deg).sum < d*m) :
    4*(xs.filter (fun x => decide (¬deg x ≤ 4*d))).length < m := by
  let ys := xs.filter (fun x => decide (¬deg x ≤ 4*d))
  have hlow : ∀ x ∈ ys, 4*d ≤ deg x := by
    intro x hx
    have h := (List.mem_filter.mp hx).2
    simp at h
    omega
  have hb := const_mul_length_le_sum ys deg (4*d) hlow
  have hm := sublist_sum_degree (xs := ys) (ys := xs) List.filter_sublist deg
  have hineq : d*(4*ys.length) < d*m := by
    rw [show d*(4*ys.length) = ys.length*(4*d) by
      simp [Nat.mul_assoc,Nat.mul_comm]]
    omega
  exact Nat.lt_of_mul_lt_mul_left hineq

/-- The two Markov estimates in §4.2, with the weaker small-degree bound
sufficient for a strict majority of good terminals. -/
theorem many_good {V : Type} (B : List V) (degb degs : V → Nat) (D T : Nat)
    (hbig : (B.map degb).sum < D*B.length)
    (hsmall : (B.map degs).sum < (D*T)*B.length) :
    ∃ good : List V, List.Sublist good B ∧ B.length < 2*good.length ∧
      ∀ v ∈ good, degb v ≤ 4*D ∧ degs v ≤ 4*D*T := by
  classical
  let f : V → Bool := fun x => decide (degb x ≤ 4*D)
  let g : V → Bool := fun x => decide (degs x ≤ 4*(D*T))
  let M := B.filter f
  let good := M.filter g
  let bad₁ := B.filter (fun v => !(f v))
  let bad₂ := M.filter (fun v => !(g v))
  have hm : (M.map degs).sum < (D*T)*B.length :=
    Nat.lt_of_le_of_lt (sublist_sum_degree List.filter_sublist degs) hsmall
  have h1 : 4*bad₁.length < B.length := by
    have h := markov_filter B degb hbig
    have hfun : (fun v => !(f v)) = (fun v => decide (¬degb v ≤ 4*D)) := by
      funext v
      by_cases hh : degb v ≤ 4*D <;> simp [f,hh]
    simpa [bad₁,hfun] using h
  have h2 : 4*bad₂.length < B.length := by
    have h := markov_filter M degs hm
    have hfun : (fun v => !(g v)) = (fun v => decide (¬degs v ≤ 4*(D*T))) := by
      funext v
      by_cases hh : degs v ≤ 4*(D*T) <;> simp [g,hh]
    simpa [bad₂,hfun] using h
  have h3 : B.length = M.length + bad₁.length := filter_parts B f
  have h4 : M.length = good.length + bad₂.length := filter_parts M g
  refine ⟨good,List.filter_sublist.trans List.filter_sublist,by omega,?_⟩
  intro v hv
  have hh := List.mem_filter.mp hv
  have hh' := List.mem_filter.mp hh.1
  have hp : degs v ≤ 4*(D*T) := by simpa [g] using hh.2
  exact ⟨by simpa [f] using hh'.2,by simpa [Nat.mul_assoc] using hp⟩

/-- Counting incidences to large centers gives both bounds used by the
minimum-core grouping proof. -/
theorem few_large_centers {D L a m I : Nat} (hD : 0 < D) (hL : 0 < L)
    (ha : (8*D*L)*a ≤ I) (hI : 2*I < D*(m+a)) :
    I < D*m ∧ 8*L*a < m := by
  have hp : D ≤ 8*D*L := by
    have h0 : D ≤ 8*D := by omega
    have h1 := Nat.mul_le_mul_left (8*D) (show 1 ≤ L by omega)
    simpa using Nat.le_trans h0 (by simpa using h1 : 8*D ≤ 8*D*L)
  have hb := Nat.le_trans (Nat.mul_le_mul_right a hp) ha
  have hc : I < D*m := by rw [Nat.mul_add] at hI; omega
  have he : D*(8*L*a) ≤ I := by
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using ha
  exact ⟨hc,Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt he hc)⟩

theorem fewer_centers_than_good {L a m g : Nat}
    (ha : 8*L*a < m) (hg : m < 2*g) : L*a < g := by
  rw [show 8*L*a = 8*(L*a) by simp [Nat.mul_assoc]] at ha
  omega

/-- The numerical comparison from §4.3: the pruning budget is strictly
cheaper than the selected bundle and fits in half the boundary. -/
theorem pruning_costs {b q t W n : Nat} (hb : 0 < b)
    (hq : 0 < q) (ht : 16*b*q ≤ t)
    (hW : W ≤ (2*q+2)*(2*t)) (hcharge : n*t ≤ W) :
    n*b < 16*b*q ∧ t+n*b ≤ 2*t := by
  have ht' : 0 < t := Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) hq) ht
  have hcount : n ≤ 4*q+4 := by
    apply Nat.le_of_mul_le_mul_right _ ht'
    have hEq : (2*q+2)*(2*t) = (4*q+4)*t := by
      rw [← Nat.mul_assoc]
      congr 1
      omega
    omega
  have H : (4*q+4)*b < 16*b*q := by
    calc
      _ < (16*q)*b := Nat.mul_lt_mul_of_pos_right (by omega) hb
      _ = _ := by simp [Nat.mul_comm,Nat.mul_left_comm]
  have hlow := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b hcount) H
  exact ⟨hlow,by omega⟩


/-- The portion C of the active tree has a single exit at a. -/
def TreeGate {A : Type} (T : Graph A) (R C : Region A) (a : A) : Prop :=
  C a ∧ (∀ u, C u → R u) ∧
  ∀ u v, C u → R v → ¬C v → T.adj u v → u = a

private theorem select_partition_subregion {A : Type} (xs : List A) {C R : Region A}
    (h : ∀ x, C x → R x) :
    (selectVertices C xs).length + (selectVertices (fun x => R x ∧ ¬C x) xs).length =
      (selectVertices R xs).length := by
  classical
  have hp : (fun x => C x ∨ (R x ∧ ¬C x)) = R := by
    funext x
    apply propext
    constructor
    · exact fun hv => hv.elim (h x) And.left
    · intro hv
      by_cases hx : C x
      · exact Or.inl hx
      · exact Or.inr ⟨hv,hx⟩
  have hz : selectVertices (fun x => C x ∧ (R x ∧ ¬C x)) xs = [] :=
    selectVertices_none (fun _ _ p => p.2.2 p.1)
  rw [selectVertices_length_union,hp,hz]
  simp

/-- The part of a gated region remaining in one component after deleting
its gate is itself a gated region in the original active forest. -/
private theorem component_below_gate {A : Type} {T : Graph A}
    (acyc : ∀ {i j}, T.adj i j → ¬Reach (deleteTreeEdge T i j) allVertices i j)
    {R C : Region A} {a x : A} (gate : TreeGate T R C a) (hx : C x ∧ x ≠ a) :
    ∃ b, TreeGate T R (componentAt T (fun v => C v ∧ v ≠ a) x) b := by
  classical
  let Q : Region A := fun v => C v ∧ v ≠ a
  let X := componentAt T Q x
  have out : ∀ u v, X u → R v → ¬X v → T.adj u v → v = a := by
    intro u v hu hv hnot he
    by_cases hvc : C v
    · by_cases hva : v = a
      · exact hva
      · exact False.elim (hnot (hu.step he ⟨hvc,hva⟩))
    · exact False.elim (hu.target.2 (gate.2.2 u v hu.target.1 hv hvc he))
  have sub : ∀ v, X v → R v := fun v hv => gate.2.1 v hv.target.1
  by_cases hadj : ∃ b, X b ∧ T.adj a b
  · obtain ⟨b,hb,he⟩ := hadj
    refine ⟨b,hb,sub,?_⟩
    intro u v hu hv hnot huv
    have e := out u v hu hv hnot huv
    subst v
    have p : TreeSide T a b u := (hb.reverse.trans hu).mono (fun {_} hh => hh.2)
    exact (treeSide_unique_neighbor acyc he (T.symm huv) p).symm
  · refine ⟨x,.refl hx,sub,?_⟩
    intro u v hu hv hnot he
    have e := out u v hu hv hnot he
    subst v
    exact False.elim (hadj ⟨u,hu,T.symm he⟩)

/-- Prune a finite weighted forest by removing one gate for each disjoint
block of at least t marks. The mark list may contain duplicates. -/
theorem prune_weighted_forest {A : Type} (T : Graph A)
    (acyc : ∀ {i j}, T.adj i j → ¬Reach (deleteTreeEdge T i j) allVertices i j)
    (vertices marks : List A) (finite : ∀ v, v ∈ vertices)
    (t : Nat) (ht : 0 < t) (R : Region A) :
    ∃ nodes : List A, (∀ a ∈ nodes, R a) ∧
      nodes.length*t ≤ (selectVertices R marks).length ∧
      ∀ x, minusList R nodes x →
        (selectVertices (componentAt T (minusList R nodes) x) marks).length < t := by
  classical
  let weight := fun Q : Region A => (selectVertices Q marks).length
  let card := fun Q : Region A => (selectVertices Q vertices).length
  have mono : ∀ {X Y : Region A}, (∀ v, X v → Y v) → weight X ≤ weight Y := by
    intro X Y h
    exact (selectVertices_mono (xs := marks) (fun v _ hv => h v hv)).length_le
  have smallGate : ∀ (R' : Region A), t ≤ weight R' →
      ∃ (C : Region A) (a : A), TreeGate T R' C a ∧ t ≤ weight C ∧
        ∀ (D : Region A) (b : A), TreeGate T R' D b → t ≤ weight D → card C ≤ card D := by
    intro R' hmass
    have aux : ∀ n, (∃ (C : Region A) (a : A), TreeGate T R' C a ∧
        t ≤ weight C ∧ card C = n) →
        ∃ (C : Region A) (a : A), TreeGate T R' C a ∧ t ≤ weight C ∧
          ∀ (D : Region A) (b : A), TreeGate T R' D b → t ≤ weight D → card C ≤ card D := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        rintro ⟨C,a,hgate,hw,hc⟩
        by_cases h : ∃ (D : Region A) (b : A), TreeGate T R' D b ∧
            t ≤ weight D ∧ card D < n
        · obtain ⟨D,b,hD,hwD,hd⟩ := h
          exact ih (card D) hd ⟨D,b,hD,hwD,rfl⟩
        · refine ⟨C,a,hgate,hw,?_⟩
          intro D b hD hwD
          exact hc ▸ (Nat.le_of_not_gt (fun hh => h ⟨D,b,hD,hwD,hh⟩))
    have hp : 0 < (selectVertices R' marks).length := by
      exact Nat.lt_of_lt_of_le ht hmass
    obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp hp
    exact aux (card R') ⟨R',a,⟨(mem_selectVertices.mp ha).2,fun _ hh => hh,
      fun _ _ _ hv hv' _ => False.elim (hv' hv)⟩,hmass,rfl⟩
  have go : ∀ n (S : Region A), weight S = n →
      ∃ nodes : List A, (∀ a ∈ nodes, S a) ∧ nodes.length*t ≤ weight S ∧
        ∀ x, minusList S nodes x →
          weight (componentAt T (minusList S nodes) x) < t := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro S hn
      by_cases hlight : weight S < t
      · refine ⟨[],by simp,by simp,?_⟩
        intro x hx
        exact Nat.lt_of_le_of_lt (mono (fun _ p => p.target.1)) hlight
      · obtain ⟨C,a,hC,hm,hmin⟩ := smallGate S (Nat.le_of_not_gt hlight)
        let rem : Region A := fun v => S v ∧ ¬C v
        have hpart : weight C + weight rem = weight S :=
          select_partition_subregion marks hC.2.1
        have hsm : weight rem < n := by omega
        obtain ⟨nodes,hsub,hcharge,hquota⟩ := ih (weight rem) hsm rem rfl
        refine ⟨a::nodes,?_,?_,?_⟩
        · intro v hv
          rcases List.mem_cons.mp hv with e | he
          · exact e ▸ hC.2.1 a hC.1
          · exact (hsub v he).1
        · simp only [List.length_cons,Nat.succ_mul]
          omega
        · let J := minusList S (a::nodes)
          intro x hx
          have neq : ∀ {v}, J v → v ≠ a :=
            fun hv hh => hv.2 (List.mem_cons.mpr (Or.inl hh))
          by_cases xin : C x
          · let Q : Region A := fun v => C v ∧ v ≠ a
            let X := componentAt T Q x
            have hxQ : Q x := ⟨xin,neq hx⟩
            obtain ⟨b,hgate⟩ := component_below_gate acyc hC hxQ
            have hcard : card X < card C :=
              selectVertices_length_lt (fun _ _ p => p.target.1) (finite a) hC.1
                (fun p => p.target.2 rfl)
            have hl : weight X < t := Nat.lt_of_not_ge
              (fun hh => (Nat.not_le_of_gt hcard) (hmin X b hgate hh))
            have stay : ∀ {v}, Reach T J x v → Q v := by
              intro v p
              exact (p.preserve (U := fun u => J u ∧ Q u) ⟨hx,hxQ⟩ (by
                intro u z hu hz he
                refine ⟨hz,?_,neq hz⟩
                by_cases hcz : C z
                · exact hcz
                · exact False.elim (hu.2.2 (hC.2.2 u z hu.2.1 hz.1 hcz he)))).2
            exact Nat.lt_of_le_of_lt (mono (fun v p =>
              p.inComponent.mono (fun {_} pp => stay pp))) hl
          · have hrem : minusList rem nodes x :=
              ⟨⟨hx.1,xin⟩,fun ht' => hx.2 (List.mem_cons_of_mem _ ht')⟩
            have stay : ∀ {v}, Reach T J x v → minusList rem nodes v := by
              intro v p
              exact (p.preserve (U := fun u => J u ∧ minusList rem nodes u) ⟨hx,hrem⟩ (by
                intro u z hu hz he
                refine ⟨hz,⟨hz.1,?_⟩,fun hh => hz.2 (List.mem_cons_of_mem _ hh)⟩
                intro hzc
                exact neq hz (hC.2.2 z u hzc hu.1.1 hu.2.1.2 (T.symm he)))).2
            exact Nat.lt_of_le_of_lt (mono (fun v p =>
              p.inComponent.mono (fun {_} pp => stay pp))) (hquota x hrem)
  exact go (weight R) R rfl

/-- The weighted forest lemma supplies the missing pruning certificate in
a decomposition. Vertices of W need not have distinct marked bags. -/
theorem TreeDecomposition.prune_marks {V : Type} {G : Graph V} {I : Region V}
    {b : Nat} (D : TreeDecomposition G I b) (W : List V)
    (mark : V → Fin (D.order+1)) (t : Nat) (ht : 0 < t) :
    ∃ nodes : List (Fin (D.order+1)), nodes.length*t ≤ W.length ∧
      ∀ a ∉ nodes, (D.markedVertices W mark nodes a).length < t := by
  classical
  obtain ⟨nodes,_,hn,hp⟩ := prune_weighted_forest D.tree D.acyclic
    (List.finRange (D.order+1)) (W.map mark) (fun v => List.mem_finRange v) t ht allVertices
  have hlen : (selectVertices allVertices (W.map mark)).length = W.length := by
    rw [selectVertices_all (P := allVertices) (fun _ _ => trivial),List.length_map]
  refine ⟨nodes,hlen ▸ hn,?_⟩
  intro a ha
  have hh := hp a ⟨trivial,ha⟩
  have he : (D.markedVertices W mark nodes a).length =
      (selectVertices (componentAt D.tree (minusList allVertices nodes) a) (W.map mark)).length := by
    have hs : minusList (allVertices : Region (Fin (D.order+1))) nodes = (fun q => q ∉ nodes) := by
      funext q
      exact propext (by simp [minusList,allVertices])
    simp [TreeDecomposition.markedVertices,selectVertices,componentAt,hs,List.filter_map,
      Function.comp_def]
  exact he ▸ hh


/-- A small footprint either gives a retirement or permits replacing S by
nothing. This is the singleton case of §4.3. -/
theorem retire_from_small_footprint {V P : Type} {H : Graph P} {G : Graph V}
    {R : Region V} {d cost : Nat} {B S W : List V}
    (hc : Connected H) (hp : Nonempty P) (hB : ValidCore H G R d B)
    (hmin : ∀ C : List V, ValidCore H G R d C → B.length ≤ C.length)
    (hS : S.Nodup) (hs : 0 < S.length) (hsb : S ⊆ B)
    (hWB : W ⊆ B) (hW : ∀ v, CoreFootprint G R B S v → v ∈ W)
    (hd : W.length ≤ d) (hcost : W.length ≤ cost) :
    Nonempty (Retirement H G R cost) := by
  classical
  by_cases hm : HasModel H G (ExchangeWindow G R B S W)
  · exact retire_of_window hc hp hB (fun {_} hv => hWB hv) (fun {_} hv => hW _ hv) hcost hm
  · obtain ⟨C,hparts,hpartsSize⟩ := split_core hS hsb
    have hquota : WindowQuota G R B S W [] d :=
      fun _ _ => ⟨W, hd, fun _ hv _ => hv⟩
    exact False.elim (exchange_impossible hB hmin hparts hpartsSize
      (fun {_} hv => hWB hv) (fun {_} hv => hW _ hv)
      (by simp) hm hquota (by simp) (by simpa using hs))

/-- Full decomposition exchange for a bundle of L selected terminals.
The excluded-pattern decomposition bound is the only treewidth input. -/
theorem retire_from_large_footprint {V P : Type} {H : Graph P} {G : Graph V}
    {R : Region V} {b q t cost : Nat} {B S W : List V}
    (hc : Connected H) (hp : Nonempty P)
    (hB : ValidCore H G R (2*t) B)
    (hmin : ∀ C : List V, ValidCore H G R (2*t) C → B.length ≤ C.length)
    (hwidth : ∀ I : Region V, (∀ ⦃v⦄, I v → R v) → ¬HasModel H G I → Nonempty (TreeDecomposition G I b))
    (hS : S.Nodup) (hs : S.length = 16*b*q) (hsb : S ⊆ B)
    (hWB : W ⊆ B) (hW : ∀ v, CoreFootprint G R B S v → v ∈ W)
    (hb : 0 < b) (hq : 0 < q) (ht : 16*b*q ≤ t)
    (hd : W.length ≤ (2*q+2)*(2*t)) (hcost : W.length ≤ cost) :
    Nonempty (Retirement H G R cost) := by
  classical
  let I := ExchangeWindow G R B S W
  by_cases hm : HasModel H G I
  · exact retire_of_window hc hp hB (fun {_} hv => hWB hv) (fun {_} hv => hW _ hv) hcost hm
  · obtain ⟨D⟩ := hwidth I (fun {_} hv => hv.1) hm
    let mark : V → Fin (D.order+1) := fun v =>
      if hi : I v then Classical.choose (D.covers hi) else ⟨0,by omega⟩
    have hm' : ∀ v, I v → v ∈ D.bag (mark v) := by
      intro v hv
      dsimp [mark]
      rw [dite_eq_left hv]
      exact Classical.choose_spec (D.covers hv)
    have ht' : 0 < t := Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) hq) ht
    obtain ⟨nodes,hcharge,hpruned⟩ := D.prune_marks W mark t ht'
    have hquota := quota_of_pruned_decomposition D mark
      (fun v _ hv => hm' v hv) nodes (fun a ha => Nat.le_of_lt (hpruned a ha))
    obtain ⟨hcheap,hbudget⟩ := pruning_costs hb hq ht hd hcharge
    obtain ⟨C,hparts,hpartsSize⟩ := split_core hS hsb
    have hsize := D.bagDeletion_size nodes
    exact False.elim (exchange_impossible hB hmin hparts hpartsSize
      (fun {_} hv => hWB hv) (fun {_} hv => hW _ hv)
      (fun {_} hv => (D.bagDeletion_mem.mp hv).1) hm hquota (by omega) (by omega))

/-- A certificate for the finite incidence estimates in §4.2. The
neighbourhood lists for a terminal account for direct edges and paths
through the small old components; each large center has at most d
neighbours. The last three fields express the averaged degree bounds. -/
structure SparseExchangeData {V A : Type} (G : Graph V) (R : Region V)
    (B : List V) (b q t D T : Nat) where
  centers : List A
  centers_nodup : centers.Nodup
  K : Graph A
  sees : V → A → Prop
  bigDegree : V → Nat
  near : V → List V
  around : A → List V
  near_core : ∀ x ∈ B, near x ⊆ B
  around_core : ∀ a ∈ centers, around a ⊆ B ∧ (around a).length ≤ 2*t
  footprint_cover : ∀ S : List V, S ⊆ B → ∀ v, CoreFootprint G R B S v →
    v ∈ S ∨ (∃ x ∈ S, v ∈ near x) ∨
    ∃ x ∈ S, ∃ a ∈ centers, sees x a ∧ v ∈ around a
  sparse_large : 8*(16*b*q)*centers.length < B.length
  sparse_incidence : (B.map bigDegree).sum < D*B.length
  sparse_small : (B.map (fun v => (near v).length)).sum < (D*T)*B.length
  induced_degree : ∀ xs : List A, xs.Nodup → xs ⊆ centers → xs ≠ [] →
    (xs.map (fun a => (neighborsIn K xs a).length)).sum < xs.length*(2*q+1)
  clique : ∀ x ∈ B, bigDegree x ≤ 4*D → (near x).length ≤ 4*D*T →
    ∀ a ∈ centers, ∀ a' ∈ centers,
      sees x a → sees x a' → a ≠ a' → K.adj a a'

/-- §4.2 and §4.3 combined. The stated sparse incidence estimates are
local to a minimum core; this conclusion does not assume a group S,
a replacement set of bags, or the existence of a retirement. -/
theorem retire_from_sparse_exchange {V A P : Type} {H : Graph P} {G : Graph V}
    {R : Region V} {b q t D T cost : Nat} {B : List V}
    (hc : Connected H) (hp : Nonempty P) (hB : ValidCore H G R (2*t) B)
    (hBN : B.Nodup)
    (hmin : ∀ C : List V, ValidCore H G R (2*t) C → B.length ≤ C.length)
    (hwidth : ∀ I : Region V, (∀ ⦃v⦄, I v → R v) → ¬HasModel H G I → Nonempty (TreeDecomposition G I b))
    (hb : 0 < b) (hq : 0 < q) (ht : 16*b*q ≤ t)
    (hfoot : (16*b*q)*(4*D*T+1) ≤ 2*t) (hcost : (2*q+2)*(2*t) ≤ cost)
    (J : SparseExchangeData (A := A) G R B b q t D T) :
    Nonempty (Retirement H G R cost) := by
  classical
  let L := 16*b*q
  have hL : 0 < L := Nat.mul_pos (by omega) hq
  obtain ⟨good,hsub,hgoodmass,hgood⟩ := many_good B J.bigDegree
    (fun v => (J.near v).length) D T J.sparse_incidence J.sparse_small
  have mass : L*J.centers.length < good.length :=
    fewer_centers_than_good J.sparse_large hgoodmass
  by_cases single : ∃ x ∈ good, ∀ a ∈ J.centers, ¬J.sees x a
  · obtain ⟨x,hx,hno⟩ := single
    have hxB := hsub.subset hx
    have hSB : [x] ⊆ B := by
      intro v hv
      have he : v = x := by simpa using hv
      exact he ▸ hxB
    let W := [x] ++ J.near x
    have hWB : W ⊆ B := fun {_} hv =>
      (List.mem_append.mp hv).elim (fun h => hSB h) (fun h => J.near_core x hxB h)
    have hf : ∀ v, CoreFootprint G R B [x] v → v ∈ W := by
      intro v hv
      rcases J.footprint_cover [x] hSB v hv with hv | ⟨y,hy,hv⟩ | ⟨y,hy,a,ha,hs,_⟩
      · exact List.mem_append_left _ hv
      · have he : y = x := by simpa using hy
        exact List.mem_append_right _ (he ▸ hv)
      · have he : y = x := by simpa using hy
        exact False.elim (hno a ha (he ▸ hs))
    have hop : 4*D*T+1 ≤ 2*t :=
      Nat.le_trans (by
        simpa using Nat.mul_le_mul_right (4*D*T+1) (show 1 ≤ L by omega)) hfoot
    have hd : W.length ≤ 2*t := by
      simp [W]
      have h := (hgood x hx).2
      omega
    have hh : 2*t ≤ (2*q+2)*(2*t) := by
      simpa using Nat.mul_le_mul_right (2*t) (show 1 ≤ 2*q+2 by omega)
    exact retire_from_small_footprint hc hp hB hmin (by simp) (by simp)
      hSB hWB hf hd (Nat.le_trans hd (Nat.le_trans hh hcost))
  · have seesSome : ∀ x ∈ good, ∃ a ∈ J.centers, J.sees x a := by
      intro x hx
      by_cases h : ∃ a ∈ J.centers, J.sees x a
      · exact h
      · exact False.elim (single ⟨x,hx,fun a ha hs => h ⟨a,ha,hs⟩⟩)
    obtain ⟨order,horder,hord⟩ := exists_lowLater J.centers J.centers_nodup (q := 2*q)
      (fun xs hxs hsub hn => exists_low_degree J.K xs (2*q) (J.induced_degree xs hxs hsub hn))
    have mass' : L*order.length < good.length := horder.length_eq.symm ▸ mass
    obtain ⟨S,region,hS,hsLen,hregion,hcover⟩ :=
      select_bundle hord J.sees good L mass'
        (fun x hx => by
          obtain ⟨a,ha,he⟩ := seesSome x hx
          exact ⟨a,horder.mem_iff.mpr ha,he⟩)
        (fun x hx a ha a' ha' => J.clique x (hsub.subset hx) (hgood x hx).1
          (hgood x hx).2 a (horder.mem_iff.mp ha) a' (horder.mem_iff.mp ha'))
    let region' := region.filter (fun a => decide (a ∈ J.centers))
    have hregion' : region'.length ≤ 2*q+1 :=
      Nat.le_trans (List.length_filter_le _ _) hregion
    have hSB := (hS.trans hsub).subset
    obtain ⟨W,hWB,hWsize,hF⟩ :=
      footprint_bound L (2*q+1) (4*D*T) (2*t) region' J.near J.around hSB
        (by omega) hregion'
        (fun x hx => ⟨(hgood x (hS.subset hx)).2, J.near_core x (hSB hx)⟩)
        (fun a ha => by
          have hh : a ∈ J.centers := by
            simpa using (List.mem_filter.mp ha).2
          exact (J.around_core a hh).symm)
        (fun v hv => by
          rcases J.footprint_cover S hSB v hv with hs | hs | ⟨x,hx,a,ha,hsee,hv⟩
          · exact Or.inl hs
          · exact Or.inr (Or.inl hs)
          · have hc' := hcover x hx a (horder.mem_iff.mpr ha) hsee
            have hr : a ∈ region' := List.mem_filter.mpr ⟨hc',by simpa using ha⟩
            exact Or.inr (Or.inr ⟨a,hr,hv⟩))
    have hbound : W.length ≤ (2*q+2)*(2*t) := by
      rw [show 2*q+2 = (2*q+1)+1 by omega, Nat.add_mul,Nat.one_mul]
      have hfoot' : L*(4*D*T+1) ≤ 2*t := hfoot
      exact Nat.le_trans hWsize (by omega)
    exact retire_from_large_footprint hc hp hB hmin hwidth
      ((hS.trans hsub).nodup hBN) hsLen hSB hWB hF hb hq ht hbound
      (Nat.le_trans hbound hcost)

end ErdosPosa
