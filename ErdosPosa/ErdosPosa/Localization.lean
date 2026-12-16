module
public import ErdosPosa.Reduction

/-! # Density localization on finite tree decompositions

A finite induced vertex set is represented by a duplicate-free list.
Directed edge incidences are counted, so average degree bounds can be
stated without division. -/

@[expose] public section
namespace ErdosPosa

theorem Reach.loc_start {V : Type} {G : Graph V} {R : Region V} {u v : V}
    (p : Reach G R u v) : R u := by
  induction p with
  | refl h => exact h
  | step _ _ _ ih => exact ih

theorem Reach.loc_end {V : Type} {G : Graph V} {R : Region V} {u v : V}
    (p : Reach G R u v) : R v := by
  cases p with
  | refl h => exact h
  | step _ _ h => exact h

theorem Reach.loc_symm {V : Type} {G : Graph V} {R : Region V} {u v : V}
    (p : Reach G R u v) : Reach G R v u := by
  induction p with
  | refl h => exact .refl h
  | step prev h hv ih =>
    exact ((Reach.refl hv).step (G.symm h) prev.loc_end).trans ih

theorem Reach.loc_mapAdj {V : Type} {G J : Graph V} {R S : Region V} {u v : V}
    (p : Reach G R u v)
    (hr : ∀ ⦃x⦄, R x → S x)
    (he : ∀ ⦃x y⦄, R x → R y → G.adj x y → J.adj x y) :
    Reach J S u v := by
  induction p with
  | refl h => exact .refl (hr h)
  | step prev h hv ih => exact ih.step (he prev.loc_end hv h) (hr hv)

/-- The graph after deleting a single undirected edge. -/
def deleteTreeEdge {I : Type} (T : Graph I) (x y : I) : Graph I where
  adj a b := T.adj a b ∧ ¬((a=x ∧ b=y) ∨ (a=y ∧ b=x))
  symm := by
    rintro a b ⟨h,hn⟩
    refine ⟨T.symm h, ?_⟩
    intro hv
    exact hn (hv.elim (fun ⟨a,b⟩ => Or.inr ⟨b,a⟩)
      (fun ⟨a,b⟩ => Or.inl ⟨b,a⟩))
  loopless := fun v h => T.loopless v h.1

theorem Reach.loc_avoidLeft {I : Type} {T : Graph I} {x y a b : I}
    (p : Reach T (fun z => z ≠ x) a b) :
    Reach (deleteTreeEdge T x y) allVertices a b :=
  p.loc_mapAdj (fun {_} _ => trivial) (fun {_ _} hu hv he =>
    ⟨he, fun h => h.elim (fun h' => hu h'.1) (fun h' => hv h'.2)⟩)

theorem Reach.loc_avoidRight {I : Type} {T : Graph I} {x y a b : I}
    (p : Reach T (fun z => z ≠ y) a b) :
    Reach (deleteTreeEdge T x y) allVertices a b :=
  p.loc_mapAdj (fun {_} _ => trivial) (fun {_ _} hu hv he =>
    ⟨he, fun h => h.elim (fun h' => hv h'.2) (fun h' => hu h'.1)⟩)

/-- The side of the deleted node x containing y. -/
def TreeSide {I : Type} (T : Graph I) (x y : I) : Region I :=
  fun z => Reach T (fun v => v ≠ x) y z

theorem treeSide_neighbor {I : Type} {T : Graph I} {x z : I}
    (p : Reach T allVertices x z) : z = x ∨ ∃ y, T.adj x y ∧ TreeSide T x y z := by
  induction p with
  | refl _ => exact .inl rfl
  | @step v w _ hvw _ ih =>
    classical
    by_cases h : w = x
    · exact .inl h
    · right
      rcases ih with e | ⟨y, hxy, hyv⟩
      · subst v
        exact ⟨w,hvw,.refl h⟩
      · exact ⟨y,hxy,hyv.step hvw h⟩

theorem treeSide_disjoint {I : Type} {T : Graph I}
    (acyclic : ∀ {i j}, T.adj i j →
      ¬Reach (deleteTreeEdge T i j) allVertices i j)
    {x y z : I} (he : T.adj x y)
    (hy : TreeSide T x y z) (hx : TreeSide T y x z) : False :=
  acyclic he (hx.loc_avoidRight.trans hy.loc_avoidLeft.loc_symm)

theorem treeSide_cover {I : Type} {T : Graph I} {x y z : I}
    (hne : x ≠ y) (p : Reach T allVertices x z) :
    TreeSide T x y z ∨ TreeSide T y x z := by
  induction p with
  | refl _ => exact .inr (.refl hne)
  | @step v w _ hvw _ ih =>
    classical
    by_cases hwx : w = x
    · subst w
      exact .inr (.refl hne)
    · by_cases hwy : w = y
      · subst w
        exact .inl (.refl hne.symm)
      · exact ih.elim (fun h => .inl (h.step hvw hwx)) (fun h => .inr (h.step hvw hwy))

theorem treeSide_unique_neighbor {I : Type} {T : Graph I}
    (acyclic : ∀ {i j}, T.adj i j →
      ¬Reach (deleteTreeEdge T i j) allVertices i j)
    {x y z : I} (hxy : T.adj x y) (hxz : T.adj x z)
    (p : TreeSide T x y z) : y = z := by
  classical
  by_cases h : y = z
  · exact h
  exfalso
  have hxx : x ≠ y := fun e => T.loopless y (e ▸ hxy)
  have hstep : (deleteTreeEdge T x y).adj x z := by
    refine ⟨hxz, ?_⟩
    rintro (⟨_,e⟩ | ⟨e,_⟩)
    · exact h e.symm
    · exact hxx e
  exact acyclic hxy (((Reach.refl (show allVertices x from trivial)).step hstep trivial).trans
    p.loc_symm.loc_avoidLeft)

/-- Classical list filtering with a propositional predicate. -/
noncomputable def selectVertices {V : Type} (R : Region V) (xs : List V) : List V :=
  xs.filter (fun v => @decide (R v) (Classical.propDecidable (R v)))

@[simp] theorem mem_selectVertices {V : Type} {R : Region V} {xs : List V} {v : V} :
    v ∈ selectVertices R xs ↔ v ∈ xs ∧ R v := by
  classical
  simp [selectVertices]

@[simp] theorem selectVertices_nil {V : Type} (R : Region V) :
    selectVertices R [] = [] := by simp [selectVertices]

theorem selectVertices_cons {V : Type} (R : Region V) (v : V) (xs : List V) :
    selectVertices R (v :: xs) =
      @ite _ (R v) (Classical.propDecidable (R v))
        (v :: selectVertices R xs) (selectVertices R xs) := by
  classical
  by_cases h : R v <;> simp [selectVertices, h]

theorem selectVertices_sublist {V : Type} (R : Region V) (xs : List V) :
    (selectVertices R xs).Sublist xs := List.filter_sublist

theorem selectVertices_congr {V : Type} {P Q : Region V} {xs : List V}
    (h : ∀ v ∈ xs, P v ↔ Q v) : selectVertices P xs = selectVertices Q xs := by
  classical
  exact List.filter_congr (fun v hv => by simp [h v hv])

theorem selectVertices_mono {V : Type} {P Q : Region V} {xs : List V}
    (h : ∀ v ∈ xs, P v → Q v) :
    (selectVertices P xs).Sublist (selectVertices Q xs) := by
  classical
  induction xs with
  | nil => simp
  | cons v xs ih =>
    have ht := ih (fun u hu => h u (by simp [hu]))
    by_cases hv : P v
    · have hq := h v (by simp) hv
      simpa [selectVertices_cons, hv, hq] using ht.cons_cons v
    · by_cases hq : Q v
      · simpa [selectVertices_cons, hv, hq] using ht.cons v
      · simpa [selectVertices_cons, hv, hq] using ht

theorem selectVertices_length_union {V : Type} (P Q : Region V) (xs : List V) :
    (selectVertices P xs).length + (selectVertices Q xs).length =
      (selectVertices (fun v => P v ∨ Q v) xs).length +
      (selectVertices (fun v => P v ∧ Q v) xs).length := by
  classical
  induction xs with
  | nil => simp
  | cons v xs ih =>
    by_cases hp : P v <;> by_cases hq : Q v <;>
      simp [selectVertices_cons, hp, hq] <;> omega

theorem selectVertices_all {V : Type} {P : Region V} {xs : List V}
    (h : ∀ v ∈ xs, P v) : selectVertices P xs = xs := by
  classical
  exact List.filter_eq_self.mpr (fun v hv => by simp [h v hv])

theorem selectVertices_none {V : Type} {P : Region V} {xs : List V}
    (h : ∀ v ∈ xs, ¬P v) : selectVertices P xs = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  exact h v (mem_selectVertices.mp hv).1 (mem_selectVertices.mp hv).2

theorem selectVertices_length_partition {V : Type} {P Q : Region V} {xs : List V}
    (hcover : ∀ v ∈ xs, P v ∨ Q v) (hdisj : ∀ v ∈ xs, ¬(P v ∧ Q v)) :
    (selectVertices P xs).length + (selectVertices Q xs).length = xs.length := by
  rw [selectVertices_length_union, selectVertices_all hcover, selectVertices_none hdisj]
  simp

theorem selectVertices_length_lt {V : Type} {P Q : Region V} {xs : List V}
    (h : ∀ v ∈ xs, P v → Q v) {v : V} (hv : v ∈ xs) (hq : Q v) (hp : ¬P v) :
    (selectVertices P xs).length < (selectVertices Q xs).length := by
  classical
  induction xs with
  | nil => simp at hv
  | cons a xs ih =>
    have ht : ∀ u ∈ xs, P u → Q u := fun u hu => h u (by simp [hu])
    rcases List.mem_cons.mp hv with he | he
    · subst a
      simp [selectVertices_cons, hq, hp]
      have haux := (selectVertices_mono ht).length_le
      omega
    · have hi := ih ht he
      by_cases ha : P a
      · have hqa := h a (by simp) ha
        simp [selectVertices_cons, ha, hqa]
        omega
      · by_cases hqa : Q a <;> simp [selectVertices_cons, ha, hqa] <;> omega


private theorem select_append {V : Type} (P : Region V) (a b : List V) :
    selectVertices P (a ++ b) = selectVertices P a ++ selectVertices P b := by
  simp [selectVertices, List.filter_append]

private theorem select_repeated {V : Type} (P : Region V) (a : List V) (n : Nat) :
    (selectVertices P (List.replicate n a).flatten).length =
      n * (selectVertices P a).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.replicate_succ, select_append, ih, Nat.succ_mul, Nat.add_comm]

private theorem centroid_with_positive_marks {I : Type} (T : Graph I)
    (nodes marks : List I) (hne : nodes ≠ [])
    (hnodes : ∀ x, x ∈ nodes) (hmarks : ∀ x, x ∈ marks)
    (conn : Connected T)
    (acyclic : ∀ {i j}, T.adj i j →
      ¬Reach (deleteTreeEdge T i j) allVertices i j) :
    ∃ x, ∀ y, 2 * (selectVertices (TreeSide T x y) marks).length ≤ marks.length := by
  classical
  let weight (x y : I) := (selectVertices (TreeSide T x y) marks).length
  let far x := nodes.maxOn (weight x) hne
  let maxWeight x := weight x (far x)
  let x := nodes.minOn maxWeight hne
  have hmax (u v : I) : weight u v ≤ maxWeight u :=
    List.le_apply_maxOn_of_mem (hnodes v)
  have hmin (v : I) : maxWeight x ≤ maxWeight v :=
    List.apply_minOn_le_of_mem (hnodes v)
  refine ⟨x, ?_⟩
  intro v
  change 2 * weight x v ≤ marks.length
  by_cases hv : 2 * weight x v ≤ marks.length
  · exact hv
  have hb : marks.length < 2 * maxWeight x := by
    have h := hmax x v
    omega
  have hbpos : 0 < maxWeight x := by omega
  have hne_far : far x ≠ x := by
    intro he
    have hempty : selectVertices (TreeSide T x (far x)) marks = [] := by
      apply selectVertices_none
      intro z _ hz
      exact hz.loc_start he
    change 0 < (selectVertices (TreeSide T x (far x)) marks).length at hbpos
    simp [hempty] at hbpos
  obtain heq | ⟨y,hxy,hy⟩ := treeSide_neighbor (conn x (far x))
  · exact False.elim (hne_far heq)
  have hsame : weight x y = maxWeight x := by
    dsimp [weight, maxWeight]
    rw [selectVertices_congr (P := TreeSide T x y) (Q := TreeSide T x (far x)) (xs := marks) (fun z _ =>
      ⟨fun hz => hy.loc_symm.trans hz, fun hz => hy.trans hz⟩)]
  have hyx : y ≠ x := fun e => T.loopless x (e ▸ hxy)
  have hsplit : weight x y + weight y x = marks.length :=
    selectVertices_length_partition (fun z _ => treeSide_cover hyx.symm (conn x z))
      (fun _ _ h => treeSide_disjoint acyclic hxy h.1 h.2)
  have hsmaller (u : I) : weight y u < maxWeight x := by
    by_cases hu : TreeSide T y x u
    · have heq : weight y u = weight y x := by
        dsimp [weight]
        rw [selectVertices_congr (P := TreeSide T y u) (Q := TreeSide T y x) (xs := marks) (fun z _ =>
          ⟨fun hz => hu.trans hz, fun hz => hu.loc_symm.trans hz⟩)]
      omega
    · rw [← hsame]
      apply selectVertices_length_lt
        (fun z _ (hz : TreeSide T y u z) => ?_) (hmarks y)
        (show TreeSide T x y y from .refl hyx)
        (fun (hz : TreeSide T y u y) => hz.loc_end rfl)
      rcases treeSide_cover hyx.symm (conn x z) with h | h
      · exact h
      · exact False.elim (hu (h.trans hz.loc_symm))
  have hstrict : maxWeight y < maxWeight x := hsmaller (far y)
  exact False.elim (Nat.not_lt_of_ge (hmin y) hstrict)

/-- A weighted centroid for any finite tree specified by the bridge axiom.
The list of marks may contain repeated nodes and need not cover the tree. -/
theorem weightedTreeCentroid {I : Type} (T : Graph I) (nodes marks : List I)
    (hne : nodes ≠ []) (hnodes : ∀ x, x ∈ nodes)
    (conn : Connected T)
    (acyclic : ∀ {i j}, T.adj i j →
      ¬Reach (deleteTreeEdge T i j) allVertices i j) :
    ∃ x, ∀ y, 2 * (selectVertices (TreeSide T x y) marks).length ≤ marks.length := by
  classical
  let k := nodes.length + 1
  let aug := (List.replicate k marks).flatten ++ nodes
  obtain ⟨x,hx⟩ := centroid_with_positive_marks T nodes aug hne hnodes
    (fun v => List.mem_append_right _ (hnodes v)) conn acyclic
  refine ⟨x, fun y => ?_⟩
  have h := hx y
  dsimp [aug] at h
  rw [select_append, List.length_append, select_repeated, List.length_append] at h
  have ha : (List.replicate k marks).flatten.length = k * marks.length := by
    induction k with
    | zero => simp
    | succ i ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]
  rw [ha] at h
  let s := (selectVertices (TreeSide T x y) marks).length
  by_cases hs : 2 * s ≤ marks.length
  · exact hs
  have hle := Nat.mul_le_mul_left k (show marks.length + 1 ≤ 2 * s by omega)
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc,
      Nat.mul_comm k 2, Nat.mul_assoc] at hle
  dsimp [s] at hle
  have hk : k = nodes.length + 1 := rfl
  omega


private theorem select_map {V I : Type} (P : Region I) (f : V → I) (xs : List V) :
    selectVertices P (xs.map f) = (selectVertices (fun v => P (f v)) xs).map f := by
  classical
  induction xs with
  | nil => simp
  | cons v xs ih => by_cases h : P (f v) <;> simp [selectVertices_cons, h, ih]

private theorem select_select {V : Type} (P Q : Region V) (xs : List V) :
    selectVertices P (selectVertices Q xs) = selectVertices (fun v => P v ∧ Q v) xs := by
  classical
  unfold selectVertices
  rw [List.filter_filter]
  exact List.filter_congr (fun v _ => by
    by_cases hp : P v <;> by_cases hq : Q v <;> simp [hp,hq])

private theorem balanced_labels {V I : Type} (label : V → I) (xs : List V)
    (labels : List I) (m : Nat) (hm : m ≤ 3 * xs.length)
    (hlabels : ∀ v ∈ xs, label v ∈ labels)
    (hfiber : ∀ a, 2 * (selectVertices (fun v => label v = a) xs).length ≤ m) :
    ∃ ls : List I,
      m ≤ 3 * (selectVertices (fun v => label v ∈ ls) xs).length ∧
      3 * (selectVertices (fun v => label v ∈ ls) xs).length ≤ 2 * m := by
  classical
  let count (ls : List I) := (selectVertices (fun v => label v ∈ ls) xs).length
  let fiber (a : I) := (selectVertices (fun v => label v = a) xs).length
  have hsingleton (a : I) : count [a] = fiber a := by
    dsimp [count, fiber]
    rw [selectVertices_congr (P := fun v => label v ∈ [a]) (Q := fun v => label v = a)
      (xs := xs) (fun v _ => by simp)]
  by_cases hbig : ∃ a, m ≤ 3 * fiber a
  · obtain ⟨a,ha⟩ := hbig
    refine ⟨[a], ?_⟩
    change m ≤ 3 * count [a] ∧ 3 * count [a] ≤ 2 * m
    rw [hsingleton]
    have h := hfiber a
    change 2 * fiber a ≤ m at h
    omega
  have hz : count [] = 0 := by
    have hh : selectVertices (fun v => label v ∈ ([] : List I)) xs = [] :=
      selectVertices_none (fun _ _ h => List.not_mem_nil h)
    change (selectVertices (fun v => label v ∈ ([] : List I)) xs).length = 0
    rw [hh]
    rfl
  have hcons (a : I) (ls : List I) : count (a :: ls) ≤ fiber a + count ls := by
    have h := selectVertices_length_union (fun v => label v = a) (fun v => label v ∈ ls) xs
    have heq : selectVertices (fun v => label v ∈ a :: ls) xs =
        selectVertices (fun v => label v = a ∨ label v ∈ ls) xs :=
      selectVertices_congr (fun v _ => List.mem_cons)
    dsimp [count, fiber]
    rw [heq]
    omega
  have hmain (ls : List I) (hl : m ≤ 3 * count ls) :
      ∃ sub : List I, m ≤ 3 * count sub ∧ 3 * count sub ≤ 2 * m := by
    induction ls with
    | nil => exact ⟨[],by omega⟩
    | cons a ls ih =>
      by_cases hh : m ≤ 3 * count ls
      · exact ih hh
      · refine ⟨a :: ls,hl,?_⟩
        have h := hcons a ls
        have hh' : ¬m ≤ 3 * fiber a := fun h' => hbig ⟨a,h'⟩
        omega
  apply hmain labels
  have hall : selectVertices (fun v => label v ∈ labels) xs = xs :=
    selectVertices_all hlabels
  simpa [count, hall] using hm

/-- Both pieces of one density-localization split. The order sum includes
at most one extra copy of the separating bag. -/
structure DensitySplit {V : Type} (G : Graph V) (xs : List V) (w : Nat) where
  left : List V
  right : List V
  left_sub : left.Sublist xs
  right_sub : right.Sublist xs
  sum_ge : xs.length ≤ left.length + right.length
  sum_le : left.length + right.length ≤ xs.length + w
  left_small : 4 * left.length ≤ 3 * xs.length
  right_small : 4 * right.length ≤ 3 * xs.length
  edges : ∀ ⦃u v⦄, u ∈ xs → v ∈ xs → G.adj u v →
    (u ∈ left ∧ v ∈ left) ∨ (u ∈ right ∧ v ∈ right)

/-- A centroid of bag marks yields a two-sided split of the current list. -/
theorem TreeDecomposition.densitySplit {V : Type} {G : Graph V} {xs : List V} {w : Nat}
    (d : TreeDecomposition G (fun v => v ∈ xs) w) (hnd : xs.Nodup)
    (hm : 12 * w < xs.length) : Nonempty (DensitySplit G xs w) := by
  classical
  let I := Fin (d.order+1)
  let nodes := List.finRange (d.order+1)
  let mark (v : V) : I :=
    if h : v ∈ xs then Classical.choose (d.covers h) else ⟨0, by omega⟩
  have hmark (v : V) (hv : v ∈ xs) : v ∈ d.bag (mark v) := by
    simpa [mark, hv] using Classical.choose_spec (d.covers hv)
  have hnodes : ∀ x : I, x ∈ nodes := List.mem_finRange
  have hn : nodes ≠ [] := fun he => by
    have h0 := hnodes (⟨0, by omega⟩ : I)
    simp [he] at h0
  obtain ⟨x,hx⟩ := weightedTreeCentroid d.tree nodes (xs.map mark) hn hnodes
    d.connected (fun he => d.acyclic he)
  let outside := selectVertices (fun v => v ∉ d.bag x) xs
  let inside := selectVertices (fun v => v ∈ d.bag x) xs
  have hin : inside.length ≤ w :=
    Nat.le_trans (((selectVertices_sublist (fun v => v ∈ d.bag x) xs).nodup hnd).length_le_of_subset
      (fun _ hv => (mem_selectVertices.mp hv).2)) (d.bound x)
  have hpart : outside.length + inside.length = xs.length :=
    selectVertices_length_partition (fun v _ => (Classical.em (v ∈ d.bag x)).symm)
      (fun v _ h => h.1 h.2)
  have hp (v : V) (hv : v ∈ outside) :
      ∃ y, d.tree.adj x y ∧ TreeSide d.tree x y (mark v) := by
    have hv' : v ∈ xs ∧ v ∉ d.bag x := mem_selectVertices.mp hv
    have hmne : mark v ≠ x := fun he => hv'.2 (he ▸ hmark v hv'.1)
    exact (treeSide_neighbor (d.connected x (mark v))).resolve_left hmne
  let label (v : V) : I := if hv : v ∈ outside then Classical.choose (hp v hv) else x
  have hlabel (v : V) (hv : v ∈ outside) :
      d.tree.adj x (label v) ∧ TreeSide d.tree x (label v) (mark v) := by
    simpa [label, hv] using Classical.choose_spec (hp v hv)
  have hlabelEdge (u v : V) (hu : u ∈ outside) (hv : v ∈ outside)
      (he : G.adj u v) : label u = label v := by
    have hu' : u ∈ xs ∧ u ∉ d.bag x := mem_selectVertices.mp hu
    have hv' : v ∈ xs ∧ v ∉ d.bag x := mem_selectVertices.mp hv
    obtain ⟨z,huz,hvz⟩ := d.edge_covered hu'.1 hv'.1 he
    have up := (d.trace u (mark u) z (hmark u hu'.1) huz).mono (S := fun i => i ≠ x)
      (fun {_} hi hix => hu'.2 (hix ▸ hi))
    have vp := (d.trace v (mark v) z (hmark v hv'.1) hvz).mono (S := fun i => i ≠ x)
      (fun {_} hi hix => hv'.2 (hix ▸ hi))
    exact treeSide_unique_neighbor (fun he' => d.acyclic he') (hlabel u hu).1 (hlabel v hv).1
      (((hlabel u hu).2.trans up).trans ((hlabel v hv).2.trans vp).loc_symm)
  have hfiber (a : I) :
      2 * (selectVertices (fun v => label v = a) outside).length ≤ xs.length := by
    have hb := hx a
    rw [select_map, List.length_map, List.length_map] at hb
    have hm :
        (selectVertices (fun v => label v = a) outside).length ≤
          (selectVertices (fun v => TreeSide d.tree x a (mark v)) xs).length := by
      dsimp [outside]
      rw [select_select]
      apply List.Sublist.length_le
      apply selectVertices_mono
      intro v hv hh
      have hl := (hlabel v (mem_selectVertices.mpr ⟨hv,hh.2⟩)).2
      rw [hh.1] at hl
      exact hl
    omega
  obtain ⟨leftLabels,hll,hlr⟩ := balanced_labels label outside nodes xs.length
    (by omega) (fun v _ => hnodes (label v)) hfiber
  let A := selectVertices (fun v => v ∈ d.bag x ∨ label v ∈ leftLabels) xs
  let B := selectVertices (fun v => v ∈ d.bag x ∨ label v ∉ leftLabels) xs
  let AO := selectVertices (fun v => label v ∈ leftLabels) outside
  let BO := selectVertices (fun v => label v ∉ leftLabels) outside
  change xs.length ≤ 3 * AO.length at hll
  change 3 * AO.length ≤ 2 * xs.length at hlr
  have hab : AO.length + BO.length = outside.length :=
    selectVertices_length_partition (fun v _ => Classical.em _) (fun _ _ h => h.2 h.1)
  have hA : A.length = inside.length + AO.length := by
    dsimp [AO, outside]
    rw [select_select]
    have hh := selectVertices_length_union (fun v => v ∈ d.bag x)
      (fun v => label v ∈ leftLabels ∧ v ∉ d.bag x) xs
    have hu : selectVertices (fun v => v ∈ d.bag x ∨
        (label v ∈ leftLabels ∧ v ∉ d.bag x)) xs = A := by
      apply selectVertices_congr
      intro v _
      by_cases hv : v ∈ d.bag x <;> simp [hv]
    have hd : selectVertices (fun v => v ∈ d.bag x ∧
        (label v ∈ leftLabels ∧ v ∉ d.bag x)) xs = [] :=
      selectVertices_none (fun _ _ h => h.2.2 h.1)
    rw [hu, hd] at hh
    simpa [inside] using hh.symm
  have hB : B.length = inside.length + BO.length := by
    dsimp [BO, outside]
    rw [select_select]
    have hh := selectVertices_length_union (fun v => v ∈ d.bag x)
      (fun v => label v ∉ leftLabels ∧ v ∉ d.bag x) xs
    have hu : selectVertices (fun v => v ∈ d.bag x ∨
        (label v ∉ leftLabels ∧ v ∉ d.bag x)) xs = B := by
      apply selectVertices_congr
      intro v _
      by_cases hv : v ∈ d.bag x <;> simp [hv]
    have hd : selectVertices (fun v => v ∈ d.bag x ∧
        (label v ∉ leftLabels ∧ v ∉ d.bag x)) xs = [] :=
      selectVertices_none (fun _ _ h => h.2.2 h.1)
    rw [hu, hd] at hh
    simpa [inside] using hh.symm
  refine ⟨⟨A,B,selectVertices_sublist _ _,selectVertices_sublist _ _,
    by omega,by omega,by omega,by omega,?_⟩⟩
  intro u v hu hv he
  have huf : u ∉ d.bag x → u ∈ outside := fun h => mem_selectVertices.mpr ⟨hu,h⟩
  have hvf : v ∉ d.bag x → v ∈ outside := fun h => mem_selectVertices.mpr ⟨hv,h⟩
  by_cases hub : u ∈ d.bag x
  · by_cases hvl : label v ∈ leftLabels
    · exact .inl ⟨mem_selectVertices.mpr ⟨hu,.inl hub⟩,mem_selectVertices.mpr ⟨hv,.inr hvl⟩⟩
    · exact .inr ⟨mem_selectVertices.mpr ⟨hu,.inl hub⟩,mem_selectVertices.mpr ⟨hv,.inr hvl⟩⟩
  · by_cases hvb : v ∈ d.bag x
    · by_cases hul : label u ∈ leftLabels
      · exact .inl ⟨mem_selectVertices.mpr ⟨hu,.inr hul⟩,mem_selectVertices.mpr ⟨hv,.inl hvb⟩⟩
      · exact .inr ⟨mem_selectVertices.mpr ⟨hu,.inr hul⟩,mem_selectVertices.mpr ⟨hv,.inl hvb⟩⟩
    · have hl := hlabelEdge u v (huf hub) (hvf hvb) he
      by_cases hul : label u ∈ leftLabels
      · exact .inl ⟨mem_selectVertices.mpr ⟨hu,.inr hul⟩,mem_selectVertices.mpr ⟨hv,.inr (hl ▸ hul)⟩⟩
      · exact .inr ⟨mem_selectVertices.mpr ⟨hu,.inr hul⟩,mem_selectVertices.mpr ⟨hv,.inr (hl ▸ hul)⟩⟩


/-- The list of ordered adjacent pairs of an induced vertex list. -/
noncomputable def graphArcs {V : Type} (G : Graph V) (xs : List V) : List (V × V) :=
  selectVertices (fun e => G.adj e.1 e.2) (xs.flatMap fun u => xs.map fun v => (u,v))

noncomputable def arcCount {V : Type} (G : Graph V) (xs : List V) : Nat :=
  (graphArcs G xs).length

private theorem mem_pairs {V : Type} {xs ys : List V} {a b : V} :
    (a,b) ∈ (xs.flatMap fun u => ys.map fun v => (u,v)) ↔ a ∈ xs ∧ b ∈ ys := by
  constructor
  · intro h
    rcases List.mem_flatMap.mp h with ⟨u,hu,h⟩
    rcases List.mem_map.mp h with ⟨v,hv,h⟩
    have h₁ : u = a := congrArg Prod.fst h
    have h₂ : v = b := congrArg Prod.snd h
    exact ⟨h₁ ▸ hu,h₂ ▸ hv⟩
  · rintro ⟨ha,hb⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

@[simp] theorem mem_graphArcs {V : Type} {G : Graph V} {xs : List V} {a b : V} :
    (a,b) ∈ graphArcs G xs ↔ a ∈ xs ∧ b ∈ xs ∧ G.adj a b := by
  rw [graphArcs, mem_selectVertices, mem_pairs]
  exact and_assoc

private theorem nodup_fst_rows {V : Type} (a : V) {ys : List V} (hy : ys.Nodup) :
    (ys.map fun v => (a,v)).Nodup := by
  induction ys with
  | nil => simp
  | cons b ys ih =>
    have h := List.nodup_cons.mp hy
    apply List.nodup_cons.mpr
    refine ⟨?_,ih h.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨v,hv,he⟩
    have he' : v = b := congrArg Prod.snd he
    exact h.1 (he' ▸ hv)

private theorem nodup_pairs {V : Type} {xs ys : List V} (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.flatMap fun u => ys.map fun v => (u,v)).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h := List.nodup_cons.mp hx
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_fst_rows a hy,ih h.2,?_⟩
    rintro ⟨u,v⟩ hp ⟨i,j⟩ hq he
    have hi : i ∈ xs := (mem_pairs.mp hq).1
    obtain ⟨v',_,hp'⟩ := List.mem_map.mp hp
    have h₁ : a = u := congrArg Prod.fst hp'
    have h₂ : u = i := congrArg Prod.fst he
    exact h.1 ((h₁.trans h₂).symm ▸ hi)

theorem graphArcs_nodup {V : Type} {G : Graph V} {xs : List V} (h : xs.Nodup) :
    (graphArcs G xs).Nodup := (selectVertices_sublist _ _).nodup (nodup_pairs h h)

theorem DensitySplit.arcCount_le {V : Type} {G : Graph V} {xs : List V} {w : Nat}
    (s : DensitySplit G xs w) (hnd : xs.Nodup) :
    arcCount G xs ≤ arcCount G s.left + arcCount G s.right := by
  have h : graphArcs G xs ⊆ graphArcs G s.left ++ graphArcs G s.right := by
    rintro ⟨u,v⟩ hv
    obtain ⟨hu,hv,he⟩ := mem_graphArcs.mp hv
    rcases s.edges hu hv he with ⟨hu',hv'⟩ | ⟨hu',hv'⟩
    · exact List.mem_append_left _ (mem_graphArcs.mpr ⟨hu',hv',he⟩)
    · exact List.mem_append_right _ (mem_graphArcs.mpr ⟨hu',hv',he⟩)
  simpa only [arcCount, ← List.length_append] using (graphArcs_nodup hnd).length_le_of_subset h

private theorem density_localization_potential {V : Type} (G : Graph V) (w D scale : Nat)
    (hw : 0 < w) (xs : List V) (hnd : xs.Nodup)
    (d : TreeDecomposition G (fun v => v ∈ xs) w) (hsize : 2*w ≤ xs.length)
    (he : (2*D) * (xs.length - w) ≤ scale * arcCount G xs) :
    ∃ ys : List V, ys.Sublist xs ∧ 0 < ys.length ∧ ys.length ≤ 12*w ∧
      D * ys.length ≤ scale * arcCount G ys := by
  suffices hgo : ∀ n (zs : List V), zs.length = n → zs.Nodup →
      TreeDecomposition G (fun v => v ∈ zs) w → 2*w ≤ n →
      (2*D)*(n-w) ≤ scale * arcCount G zs →
      ∃ ys : List V, ys.Sublist zs ∧ 0 < ys.length ∧ ys.length ≤ 12*w ∧
        D * ys.length ≤ scale * arcCount G ys from hgo _ xs rfl hnd d hsize he
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro zs hn hzn td hs hd
    by_cases hsmall : n ≤ 12*w
    · refine ⟨zs,.refl _,by omega,by omega,?_⟩
      have hh := Nat.mul_le_mul_left D (show n ≤ 2*(n-w) by omega)
      rw [← Nat.mul_assoc, Nat.mul_comm D 2] at hh
      exact Nat.le_trans (hn ▸ hh) hd
    · obtain ⟨sp⟩ := td.densitySplit hzn (by omega)
      have lsmall := sp.left_small
      have rsmall := sp.right_small
      have sumlo := sp.sum_ge
      have sumhi := sp.sum_le
      have loL : 2*w ≤ sp.left.length := by omega
      have loR : 2*w ≤ sp.right.length := by omega
      have ltL : sp.left.length < n := by omega
      have ltR : sp.right.length < n := by omega
      have hsum := Nat.mul_le_mul_left (2*D)
        (show (sp.left.length-w) + (sp.right.length-w) ≤ n-w by omega)
      rw [Nat.mul_add] at hsum
      have hcover := Nat.mul_le_mul_left scale (sp.arcCount_le hzn)
      rw [Nat.mul_add] at hcover
      by_cases hleft : (2*D)*(sp.left.length-w) ≤ scale * arcCount G sp.left
      · obtain ⟨ys,hy,hyp,hys,hyd⟩ := ih _ ltL sp.left rfl (sp.left_sub.nodup hzn)
          (td.restrict (fun {_} hv => sp.left_sub.subset hv)) loL hleft
        exact ⟨ys,hy.trans sp.left_sub,hyp,hys,hyd⟩
      · have hright : (2*D)*(sp.right.length-w) ≤ scale * arcCount G sp.right := by omega
        obtain ⟨ys,hy,hyp,hys,hyd⟩ := ih _ ltR sp.right rfl (sp.right_sub.nodup hzn)
          (td.restrict (fun {_} hv => sp.right_sub.subset hv)) loR hright
        exact ⟨ys,hy.trans sp.right_sub,hyp,hys,hyd⟩

/-- Checkpoint 3, §3: the average degree in the retained induced graph
is at least one half of that in the input induced graph. This is written
by cross multiplication, using counts of ordered adjacent vertex pairs. -/
theorem density_localization {V : Type} {G : Graph V} {xs : List V} {w : Nat}
    (d : TreeDecomposition G (fun v => v ∈ xs) w) (hnd : xs.Nodup)
    (hw : 0 < w) (hn : 0 < xs.length) :
    ∃ ys : List V, ys.Sublist xs ∧ 0 < ys.length ∧ ys.length ≤ 12*w ∧
      arcCount G xs * ys.length ≤ (2*xs.length) * arcCount G ys := by
  by_cases hsmall : xs.length ≤ 12*w
  · refine ⟨xs,.refl _,hn,hsmall,?_⟩
    rw [Nat.mul_comm (arcCount G xs) xs.length, Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by decide)
  · apply density_localization_potential G w (arcCount G xs) (2*xs.length)
      hw xs hnd d (by omega)
    have h := Nat.mul_le_mul_left (2*arcCount G xs) (Nat.sub_le xs.length w)
    simpa only [Nat.mul_assoc, Nat.mul_comm (arcCount G xs) xs.length] using h

/-- The integer-threshold form used in the sparsity argument. -/
theorem density_localization_threshold {V : Type} {G : Graph V} {xs : List V} {w D : Nat}
    (d : TreeDecomposition G (fun v => v ∈ xs) w) (hnd : xs.Nodup)
    (hw : 0 < w) (hn : 0 < xs.length) (havg : (2*D) * xs.length ≤ arcCount G xs) :
    ∃ ys : List V, ys.Sublist xs ∧ 0 < ys.length ∧ ys.length ≤ 12*w ∧
      D * ys.length ≤ arcCount G ys := by
  by_cases hsmall : xs.length ≤ 12*w
  · exact ⟨xs,.refl _,hn,hsmall, Nat.le_trans
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))) havg⟩
  · have h : (2*D)*(xs.length-w) ≤ 1 * arcCount G xs := by
      simpa only [Nat.one_mul] using
        Nat.le_trans (Nat.mul_le_mul_left (2*D) (Nat.sub_le xs.length w)) havg
    simpa only [Nat.one_mul] using density_localization_potential G w D 1 hw xs hnd d (by omega) h

end ErdosPosa
