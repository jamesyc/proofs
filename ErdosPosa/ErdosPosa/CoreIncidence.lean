module
public import ErdosPosa.Exchange
public import ErdosPosa.Incidence
public import ErdosPosa.Counting
public import ErdosPosa.Contraction

@[expose] public section
namespace ErdosPosa

/-- A minimum core in the induced active region has no inactive vertex. -/
theorem min_core_active {V P : Type} {H : Graph P} {G : Graph V} {R : Region V}
    {d : Nat} {B : List V} (hB : ValidCore H G R d B)
    (hmin : ∀ C : List V, ValidCore H G R d C → B.length ≤ C.length)
    {v : V} (hv : v ∈ B) : R v := by
  classical
  by_cases hvr : R v
  · exact hvr
  · let C := selectVertices R B
    have same : minusList R C = minusList R B := by
      funext x
      apply propext
      constructor
      · rintro ⟨hx,hn⟩
        exact ⟨hx,fun hm => hn (mem_selectVertices.mpr ⟨hm,hx⟩)⟩
      · rintro ⟨hx,hn⟩
        exact ⟨hx,fun hm => hn (mem_selectVertices.mp hm).1⟩
    have hC : ValidCore H G R d C := by
      intro x hx hh
      have hxB : minusList R B x := by rw [← same]; exact ⟨hx,hh⟩
      simpa [same] using hB x hxB.1 hxB.2
    have hcheap : C.length < B.length := by
      have hl := selectVertices_length_lt (P := R) (Q := allVertices)
        (fun _ _ _ => trivial) hv trivial hvr
      simpa [C,selectVertices_all (P := allVertices) (fun _ _ => trivial)] using hl
    exact False.elim ((Nat.not_lt_of_ge (hmin C hC)) hcheap)

abbrev CoreTerminal {V : Type} (B : List V) := {x : V // x ∈ B}

abbrev OutsideCore {V : Type} (R : Region V) (B : List V) := {x : V // minusList R B x}

def coreComponentSetoid {V : Type} (G : Graph V) (R : Region V) (B : List V) :
    Setoid (OutsideCore R B) where
  r x y := Reach G (minusList R B) x.val y.val
  iseqv := ⟨fun x => .refl x.property, fun p => p.reverse, fun p q => p.trans q⟩

abbrev CoreComponent {V : Type} (G : Graph V) (R : Region V) (B : List V) :=
  Quotient (coreComponentSetoid G R B)

def componentOf {V : Type} {G : Graph V} {R : Region V} {B : List V}
    (x : OutsideCore R B) : CoreComponent G R B :=
  Quotient.mk (coreComponentSetoid G R B) x

def actualComponent {V : Type} {G : Graph V} {R : Region V} {B : List V}
    (c : CoreComponent G R B) : Region V :=
  fun v => ∃ h : minusList R B v, componentOf ⟨v,h⟩ = c

theorem componentOf_eq_iff {V : Type} {G : Graph V} {R : Region V} {B : List V}
    {x y : OutsideCore R B} :
    (componentOf x : CoreComponent G R B) = componentOf y ↔
      Reach G (minusList R B) x.val y.val :=
  ⟨Quotient.exact, Quotient.sound (s := coreComponentSetoid G R B)⟩

theorem actualComponent_eq {V : Type} {G : Graph V} {R : Region V} {B : List V}
    (x : OutsideCore R B) :
    actualComponent (componentOf x : CoreComponent G R B) =
      componentAt G (minusList R B) x.val := by
  funext v
  apply propext
  constructor
  · rintro ⟨h,e⟩
    exact (componentOf_eq_iff.mp e).reverse
  · intro p
    exact ⟨p.target,componentOf_eq_iff.mpr p.reverse⟩

noncomputable def actualNeighborhood {V : Type} {G : Graph V} {R : Region V} {B : List V}
    (c : CoreComponent G R B) : List V :=
  selectVertices (BoundaryIn G R (actualComponent c)) B

theorem actualComponent_active {V : Type} {G : Graph V} {R : Region V} {B : List V}
    {c : CoreComponent G R B} {v : V} (h : actualComponent c v) : minusList R B v :=
  h.choose

theorem actualComponent_boundary {V : Type} {G : Graph V} {R : Region V} {B : List V}
    {c : CoreComponent G R B} {v : V} :
    v ∈ actualNeighborhood c ↔ BoundaryIn G R (actualComponent c) v := by
  classical
  constructor
  · exact fun hv => (mem_selectVertices.mp hv).2
  · rintro ⟨hv,hn,u,⟨hu,he⟩,ha⟩
    by_cases hvB : v ∈ B
    · exact mem_selectVertices.mpr ⟨hvB,hv,hn,u,⟨hu,he⟩,ha⟩
    · have hp : Reach G (minusList R B) u v := (Reach.refl hu).step ha ⟨hv,hvB⟩
      exact False.elim (hn ⟨hp.target,(componentOf_eq_iff.mpr hp.reverse).trans he⟩)

theorem actualNeighborhood_nodup {V : Type} {G : Graph V} {R : Region V} {B : List V}
    (c : CoreComponent G R B) (hBN : B.Nodup) : (actualNeighborhood c).Nodup :=
  (selectVertices_sublist _ B).nodup hBN

theorem actualNeighborhood_size {V P : Type} {H : Graph P} {G : Graph V} {R : Region V}
    {d : Nat} {B : List V} (hB : ValidCore H G R d B) (hBN : B.Nodup)
    (c : CoreComponent G R B) : (actualNeighborhood c).length ≤ d := by
  induction c using Quotient.inductionOn with
  | _ x =>
    obtain ⟨_,L,hL,hN⟩ := hB x.val x.property.1 x.property.2
    apply Nat.le_trans (actualNeighborhood_nodup _ hBN |>.length_le_of_subset ?_) hL
    intro v hv
    apply hN
    have hh := actualComponent_boundary.mp hv
    change BoundaryIn G R (actualComponent (componentOf x : CoreComponent G R B)) v at hh
    rw [actualComponent_eq x] at hh
    exact hh

theorem core_affected_iff {V : Type} {G : Graph V} {R : Region V} {B S : List V}
    {v : V} (hSB : S ⊆ B) (hBR : ∀ x ∈ B, R x) :
    Affected G R B S v ↔ ∃ c : CoreComponent G R B,
      actualComponent c v ∧ ∃ x ∈ S, x ∈ actualNeighborhood c := by
  constructor
  · rintro ⟨x,hx,u,he,p⟩
    let u' : OutsideCore R B := ⟨u,p.source⟩
    have hv : actualComponent (componentOf u' : CoreComponent G R B) v := by
      rw [actualComponent_eq u']
      exact p
    have hu : actualComponent (componentOf u' : CoreComponent G R B) u := ⟨p.source,rfl⟩
    refine ⟨componentOf u',hv,x,hx,actualComponent_boundary.mpr ?_⟩
    exact ⟨hBR x (hSB hx),fun hc => (actualComponent_active hc).2 (hSB hx),u,hu,G.symm he⟩
  · rintro ⟨c,⟨hv,ev⟩,x,hx,hn⟩
    obtain ⟨_,_,u,⟨hu,eu⟩,he⟩ := actualComponent_boundary.mp hn
    exact ⟨x,hx,u,G.symm he,componentOf_eq_iff.mp (eu.trans ev.symm)⟩

/-- The actual incidence graph of a core: terminal singletons on the left,
and the reachability classes of its complement on the right. -/
def coreIncidence {V : Type} (G : Graph V) (R : Region V) (B : List V) :
    Graph (CoreTerminal B ⊕ CoreComponent G R B) where
  adj
    | .inl x, .inl y => G.adj x.val y.val
    | .inl x, .inr c => x.val ∈ actualNeighborhood c
    | .inr c, .inl x => x.val ∈ actualNeighborhood c
    | .inr _, .inr _ => False
  symm := by
    rintro (x|c) (y|e) h
    · exact G.symm h
    · exact h
    · exact h
    · exact h
  loopless := by
    rintro (x|c)
    · exact G.loopless x.val
    · exact id

/-- Contract the actual old components, leaving each core vertex distinct. -/
def coreIncidenceModel {V : Type} (G : Graph V) (R : Region V) (B : List V) :
    Model (coreIncidence G R B) G where
  branch
    | .inl x => fun v => v = x.val
    | .inr c => actualComponent c
  inhabit := by
    rintro (x|c)
    · exact ⟨x.val,rfl⟩
    · induction c using Quotient.inductionOn with
      | _ x => exact ⟨x.val,x.property,rfl⟩
  disjoint := by
    rintro (x|c) (y|e) v hx hy
    · exact congrArg Sum.inl (Subtype.ext (hx.symm.trans hy))
    · exact False.elim ((actualComponent_active hy).2 (hx ▸ x.property))
    · exact False.elim ((actualComponent_active hx).2 (hy ▸ y.property))
    · obtain ⟨hu,he⟩ := hx
      obtain ⟨hv,hf⟩ := hy
      exact congrArg Sum.inr (he.symm.trans hf)
  connected := by
    rintro (x|c) u v hu hv
    · change u = x.val at hu
      change v = x.val at hv
      subst u
      subst v
      exact .refl rfl
    · obtain ⟨hU,eU⟩ := hu
      obtain ⟨hV,eV⟩ := hv
      have p : Reach G (minusList R B) u v := componentOf_eq_iff.mp (eU.trans eV.symm)
      exact p.inComponent.mono (fun {_} pp =>
        ⟨pp.target,(componentOf_eq_iff.mpr pp.reverse).trans eU⟩)
  edges := by
    rintro (x|c) (y|e) he
    · exact ⟨x.val,y.val,rfl,rfl,he⟩
    · obtain ⟨_,_,u,hu,ha⟩ := actualComponent_boundary.mp he
      exact ⟨x.val,u,rfl,hu,G.symm ha⟩
    · obtain ⟨_,_,u,hu,ha⟩ := actualComponent_boundary.mp he
      exact ⟨u,y.val,hu,rfl,ha⟩
    · exact False.elim he

theorem coreIncidence_active {V : Type} {G : Graph V} {R : Region V} {B : List V}
    (hBR : ∀ x ∈ B, R x) : (coreIncidenceModel G R B).In R := by
  rintro v ⟨(x|c),hv⟩
  · change v = x.val at hv
    exact hv ▸ hBR x.val x.property
  · exact (actualComponent_active hv).1

/-- These are the genuine components of the complement, not an assumed
certificate of an abstract incidence model. -/
noncomputable def corePieces {V P : Type} {H : Graph P} {G : Graph V} {R : Region V}
    {d : Nat} {B : List V} (hB : ValidCore H G R d B) (hBN : B.Nodup) :
    Pieces (C := CoreComponent G R B) H G R d where
  component := actualComponent
  neighborhood := actualNeighborhood
  active := fun hv => (actualComponent_active hv).1
  free := by
    intro c
    induction c using Quotient.inductionOn with
    | _ x =>
      change ¬HasModel H G (actualComponent (componentOf x : CoreComponent G R B))
      rw [actualComponent_eq x]
      exact (hB x.val x.property.1 x.property.2).1
  boundary := by
    classical
    intro c x y hx hy he
    by_cases hin : actualComponent c y
    · exact Or.inl hin
    · exact Or.inr (actualComponent_boundary.mpr ⟨hy,hin,x,hx,he⟩)
  outside := by
    intro c a v hv hN
    exact (actualComponent_active hv).2 (mem_selectVertices.mp hN).1
  degree := actualNeighborhood_size hB hBN


theorem coreTerminals_nodup {V : Type} {B : List V} (hB : B.Nodup) : B.attach.Nodup := by
  have hh : (B.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
  exact List.Pairwise.of_map (S := fun x y : V => x ≠ y) Subtype.val
    (fun a b h e => h (congrArg Subtype.val e)) hh

/-- All old components have a finite duplicate-free enumeration. -/
theorem exists_components_enum {V : Type} (G : Graph V) (R : Region V) (B U : List V)
    (hU : ∀ x, R x → x ∈ U) :
    ∃ C : List (CoreComponent G R B), C.Nodup ∧ ∀ c, c ∈ C := by
  let off := selectVertices (minusList R B) U
  let repr : CoreTerminal off → OutsideCore R B := fun x =>
    ⟨x.val,(mem_selectVertices.mp x.property).2⟩
  let raw : List (CoreComponent G R B) := off.attach.map (fun x => componentOf (repr x))
  obtain ⟨C,_,hC,hEq⟩ := dedup_list raw
  refine ⟨C,hC,?_⟩
  intro c
  obtain ⟨x,hx⟩ := Quotient.exists_rep c
  let a : CoreTerminal off := ⟨x.val,mem_selectVertices.mpr ⟨hU x.val x.property.1,x.property⟩⟩
  exact (hEq c).mp (List.mem_map.mpr ⟨a,List.mem_attach _ _,hx⟩)

theorem selectVertices_through_map {V A : Type} (f : V → A) (P : Region A) (xs : List V) :
    selectVertices P (xs.map f) =
      (selectVertices (fun x => P (f x)) xs).map f := by
  classical
  simp [selectVertices,List.filter_map,Function.comp_def]

noncomputable def incidentTerminals {V : Type} {G : Graph V} {R : Region V} {B : List V}
    (c : CoreComponent G R B) : List (CoreTerminal B) :=
  selectVertices (fun x => x.val ∈ actualNeighborhood c) B.attach

theorem incidentTerminals_map_val {V : Type} {G : Graph V} {R : Region V} {B : List V}
    (c : CoreComponent G R B) : (incidentTerminals c).map Subtype.val = actualNeighborhood c := by
  unfold incidentTerminals
  rw [← selectVertices_through_map,List.attach_map_subtype_val]
  unfold actualNeighborhood
  apply selectVertices_congr
  intro v hv
  have he : v ∈ selectVertices (BoundaryIn G R (actualComponent c)) B ↔
      v ∈ B ∧ BoundaryIn G R (actualComponent c) v := mem_selectVertices
  simp [he,hv]

theorem incidentTerminals_length {V : Type} {G : Graph V} {R : Region V} {B : List V}
    (c : CoreComponent G R B) : (incidentTerminals c).length = (actualNeighborhood c).length := by
  rw [← incidentTerminals_map_val c,List.length_map]

theorem incidentTerminals_mem {V : Type} {G : Graph V} {R : Region V} {B : List V}
    {c : CoreComponent G R B} {x : CoreTerminal B} :
    x ∈ incidentTerminals c ↔ x.val ∈ actualNeighborhood c := by
  unfold incidentTerminals
  rw [mem_selectVertices]
  exact ⟨And.right,fun h => ⟨List.mem_attach _ _,h⟩⟩


theorem arcCount_rows {V : Type} (G : Graph V) (xs : List V) :
    arcCount G xs = (xs.map (fun x => (neighborsIn G xs x).length)).sum := by
  classical
  simp [arcCount,graphArcs,selectVertices,neighborsIn,List.filter_flatMap,List.filter_map,
    List.length_flatMap,Function.comp_def]

def bipartite {X Y : Type} (adj : X → Y → Prop) : Graph (X ⊕ Y) where
  adj
    | .inl x,.inr y => adj x y
    | .inr y,.inl x => adj x y
    | _,_ => False
  symm := by rintro (x|y) (x'|y') h <;> exact h
  loopless := by rintro (x|y) <;> exact id

private theorem filter_row_count {X : Type} (F : List X) (f : X → Prop) :
    (selectVertices f F).length =
      (F.map (fun x => (@decide (f x) (Classical.propDecidable (f x))).toNat)).sum := by
  classical
  induction F with
  | nil => simp
  | cons x F ih => by_cases h : f x <;> simp [selectVertices_cons,h,ih,Nat.add_comm]

/-- Counting either side of a finite incidence graph gives the same total
number of incidences. -/
theorem incidence_rows_cols {X Y : Type} (rel : X → Y → Prop) (xs : List X) (ys : List Y) :
    (xs.map (fun x => (selectVertices (rel x) ys).length)).sum =
      (ys.map (fun y => (selectVertices (fun x => rel x y) xs).length)).sum := by
  simp only [filter_row_count]
  exact double_count xs ys (fun x y => (@decide (rel x y) (Classical.propDecidable (rel x y))).toNat)

theorem bipartite_arcs {X Y : Type} (rel : X → Y → Prop) (xs : List X) (ys : List Y) :
    arcCount (bipartite rel) (xs.map Sum.inl ++ ys.map Sum.inr) =
      2*(xs.map (fun x => (selectVertices (rel x) ys).length)).sum := by
  classical
  rw [arcCount_rows,List.map_append,List.sum_append,List.map_map,List.map_map]
  have append (P : Region (X⊕Y)) (as bs : List (X⊕Y)) :
      selectVertices P (as ++ bs) = selectVertices P as ++ selectVertices P bs := by
    simp [selectVertices,List.filter_append]
  have hl (x : X) : (neighborsIn (bipartite rel) (xs.map Sum.inl ++ ys.map Sum.inr) (.inl x)).length =
      (selectVertices (rel x) ys).length := by
    change (selectVertices (fun z => (bipartite rel).adj (.inl x) z)
      (xs.map Sum.inl ++ ys.map Sum.inr)).length = _
    rw [append,selectVertices_through_map,selectVertices_through_map]
    have hn : selectVertices (fun z => (bipartite rel).adj (.inl x) (.inl z)) xs = [] :=
      selectVertices_none (fun _ _ h => h)
    rw [hn]
    simp only [List.map_nil,List.nil_append,List.length_map]
    rfl
  have hr (y : Y) : (neighborsIn (bipartite rel) (xs.map Sum.inl ++ ys.map Sum.inr) (.inr y)).length =
      (selectVertices (fun x => rel x y) xs).length := by
    change (selectVertices (fun z => (bipartite rel).adj (.inr y) z)
      (xs.map Sum.inl ++ ys.map Sum.inr)).length = _
    rw [append,selectVertices_through_map,selectVertices_through_map]
    have hn : selectVertices (fun z => (bipartite rel).adj (.inr y) (.inr z)) ys = [] :=
      selectVertices_none (fun _ _ h => h)
    rw [hn]
    simp only [List.map_nil,List.append_nil,List.length_map]
    rfl
  simp only [Function.comp_def,hl,hr]
  rw [← incidence_rows_cols rel xs ys]
  omega

/-- The large-center incidence subgraph of the contracted complement. -/
def coreBipartite {V : Type} (G : Graph V) (R : Region V) (B : List V) :
    Graph (CoreTerminal B ⊕ CoreComponent G R B) :=
  bipartite (fun x c => x.val ∈ actualNeighborhood c)

theorem coreBipartite_subgraph {V : Type} {G : Graph V} {R : Region V} {B : List V} {u v} :
    (coreBipartite G R B).adj u v → (coreIncidence G R B).adj u v := by
  rcases u with (x|c) <;> rcases v with (y|e) <;> intro h
  · exact False.elim h
  · exact h
  · exact h
  · exact False.elim h

noncomputable def largeCoreCenters {V : Type} {G : Graph V} {R : Region V} {B : List V}
    (C : List (CoreComponent G R B)) (T : Nat) : List (CoreComponent G R B) :=
  selectVertices (fun c => T < (actualNeighborhood c).length) C

noncomputable def smallCoreCenters {V : Type} {G : Graph V} {R : Region V} {B : List V}
    (C : List (CoreComponent G R B)) (T : Nat) : List (CoreComponent G R B) :=
  selectVertices (fun c => (actualNeighborhood c).length ≤ T) C

noncomputable def coreBigDegree {V : Type} {G : Graph V} {R : Region V} {B : List V}
    (A : List (CoreComponent G R B)) (x : V) : Nat :=
  (selectVertices (fun c => x ∈ actualNeighborhood c) A).length

theorem bipartite_core_degree {V : Type} (G : Graph V) (R : Region V) (B : List V)
    (A : List (CoreComponent G R B)) :
    arcCount (coreBipartite G R B) (B.attach.map Sum.inl ++ A.map Sum.inr) =
    2*(B.map (coreBigDegree A)).sum := by
  rw [coreBipartite,bipartite_arcs]
  change 2*(B.attach.map (fun x => coreBigDegree A x.val)).sum = _
  rw [List.attach_map_val]

theorem lower_large_incidence {V : Type} {G : Graph V} {R : Region V} {B : List V}
    (C : List (CoreComponent G R B)) (T : Nat) :
    T*(largeCoreCenters C T).length ≤ (B.map (coreBigDegree (largeCoreCenters C T))).sum := by
  let A := largeCoreCenters C T
  have hrow : (B.map (coreBigDegree A)).sum =
      (A.map (fun c => (actualNeighborhood c).length)).sum := by
    calc
      _ = (B.attach.map (fun x => (selectVertices (fun c => x.val ∈ actualNeighborhood c) A).length)).sum := by
        change _ = (B.attach.map (fun x => coreBigDegree A x.val)).sum
        rw [List.attach_map_val]
      _ = (A.map (fun c => (selectVertices (fun (x : CoreTerminal B) => x.val ∈ actualNeighborhood c) B.attach).length)).sum := by
        exact incidence_rows_cols _ _ _
      _ = _ := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro c _
        exact incidentTerminals_length c
  rw [show (B.map (coreBigDegree (largeCoreCenters C T))).sum =
        (B.map (coreBigDegree A)).sum by rfl,hrow]
  have hh : ∀ c ∈ A, T ≤ (actualNeighborhood c).length := fun c hc =>
    Nat.le_of_lt (mem_selectVertices.mp hc).2
  rw [Nat.mul_comm]
  exact const_mul_length_le_sum A (fun c => (actualNeighborhood c).length) T hh

/-- The torso on the terminals after completing small-center neighborhoods. -/
def coreTorso {V : Type} (G : Graph V) {R : Region V} {B : List V}
    (small : List (CoreComponent G R B)) : Graph (CoreTerminal B) where
  adj x y := x ≠ y ∧
    (G.adj x.val y.val ∨ ∃ c ∈ small, x.val ∈ actualNeighborhood c ∧ y.val ∈ actualNeighborhood c)
  symm := by
    rintro x y ⟨hn,h|⟨c,hc,hx,hy⟩⟩
    · exact ⟨hn.symm,Or.inl (G.symm h)⟩
    · exact ⟨hn.symm,Or.inr ⟨c,hc,hy,hx⟩⟩
  loopless := fun _ h => h.1 rfl

noncomputable def coreNear {V : Type} {G : Graph V} {R : Region V} {B : List V}
    (small : List (CoreComponent G R B)) (v : V) : List V := by
  classical
  exact if hv : v ∈ B then (neighborsIn (coreTorso G small) B.attach ⟨v,hv⟩).map Subtype.val else []

theorem coreNear_subset {V : Type} {G : Graph V} {R : Region V} {B : List V}
    (small : List (CoreComponent G R B)) (v : V) : coreNear small v ⊆ B := by
  classical
  intro u hu
  by_cases hv : v ∈ B
  · have hh : u ∈ (neighborsIn (coreTorso G small) B.attach ⟨v,hv⟩).map Subtype.val := by
      simpa [coreNear,hv] using hu
    obtain ⟨x,_,he⟩ := List.mem_map.mp hh
    exact he ▸ x.property
  · simp [coreNear,hv] at hu

theorem coreNear_len_eq {V : Type} {G : Graph V} {R : Region V} {B : List V}
    (small : List (CoreComponent G R B)) (x : CoreTerminal B) :
    (coreNear small x.val).length = (neighborsIn (coreTorso G small) B.attach x).length := by
  classical
  simp [coreNear,x.property]

theorem torso_core_degree {V : Type} {G : Graph V} {R : Region V} {B : List V}
    (small : List (CoreComponent G R B)) :
    arcCount (coreTorso G small) B.attach = (B.map (fun x => (coreNear small x).length)).sum := by
  rw [arcCount_rows]
  calc
    _ = (B.attach.map (fun x => (coreNear small x.val).length)).sum :=
      congrArg List.sum (List.map_congr_left (fun x _ => (coreNear_len_eq small x).symm))
    _ = _ := by rw [List.attach_map_val (f := fun x : V => (coreNear small x).length)]

theorem mem_coreNear {V : Type} {G : Graph V} {R : Region V} {B : List V}
    (small : List (CoreComponent G R B)) {x v : V} (hx : x ∈ B) (hv : v ∈ B)
    (he : (coreTorso G small).adj ⟨x,hx⟩ ⟨v,hv⟩) : v ∈ coreNear small x := by
  classical
  simp only [coreNear,dite_eq_left hx,List.mem_map]
  exact ⟨⟨v,hv⟩,mem_neighborsIn.mpr ⟨List.mem_attach _ _,he⟩,rfl⟩

theorem actual_footprint_cover {V : Type} {G : Graph V} {R : Region V} {B : List V}
    (C : List (CoreComponent G R B)) (hC : ∀ c, c ∈ C) (T : Nat)
    (hBR : ∀ x ∈ B, R x) (S : List V) (hSB : S ⊆ B) :
    ∀ v, CoreFootprint G R B S v →
      v ∈ S ∨ (∃ x ∈ S, v ∈ coreNear (smallCoreCenters C T) x) ∨
      ∃ x ∈ S, ∃ a ∈ largeCoreCenters C T, x ∈ actualNeighborhood a ∧ v ∈ actualNeighborhood a := by
  classical
  rintro v ⟨hv,hs | ⟨x,hx,he⟩ | ⟨u,ha,he⟩⟩
  · exact Or.inl hs
  · have hne : (⟨x,hSB hx⟩ : CoreTerminal B) ≠ ⟨v,hv⟩ := by
      intro hh
      have h := congrArg Subtype.val hh
      change x = v at h
      subst v
      exact G.loopless x he
    exact Or.inr (Or.inl ⟨x,hx,mem_coreNear _ (hSB hx) hv ⟨hne,Or.inl he⟩⟩)
  · obtain ⟨a,hu,x,hx,hax⟩ := (core_affected_iff hSB hBR).mp ha
    have hav : v ∈ actualNeighborhood a :=
      actualComponent_boundary.mpr ⟨hBR v hv,fun hc => (actualComponent_active hc).2 hv,u,hu,he⟩
    by_cases hh : x = v
    · exact Or.inl (hh ▸ hx)
    by_cases large : T < (actualNeighborhood a).length
    · exact Or.inr (Or.inr ⟨x,hx,a,mem_selectVertices.mpr ⟨hC a,large⟩,hax,hav⟩)
    · have hsmall : a ∈ smallCoreCenters C T :=
        mem_selectVertices.mpr ⟨hC a,Nat.le_of_not_gt large⟩
      have hne : (⟨x,hSB hx⟩ : CoreTerminal B) ≠ ⟨v,hv⟩ :=
        fun e => hh (congrArg Subtype.val e)
      exact Or.inr (Or.inl ⟨x,hx,mem_coreNear _ (hSB hx) hv ⟨hne,Or.inr ⟨a,hsmall,hax,hav⟩⟩⟩)


def zeroStarQuotient {A : Type} (J : Graph A) : StarQuotient J J where
  home := some
  center := id
  hasCenter := fun _ => rfl
  star := fun h => Or.inl (Option.some.inj h)
  realizes := fun {_ _} h => ⟨_,_,rfl,rfl,h⟩

/-- Sparsity of all disjoint-star minor subgraphs of the actual incidence graph. -/
def CoreStarSparse {V : Type} (G : Graph V) (R : Region V) (B : List V) (D : Nat) : Prop :=
  ∀ (Q : Type) (J : Graph Q), StarQuotient (coreIncidence G R B) J →
    ∀ xs : List Q, xs.Nodup → 0 < xs.length → arcCount J xs < D*xs.length

private theorem sum_list_nodup {X Y : Type} {xs : List X} {ys : List Y}
    (hx : xs.Nodup) (hy : ys.Nodup) : ((xs.map Sum.inl) ++ (ys.map Sum.inr)).Nodup := by
  rw [List.nodup_append]
  refine ⟨List.Pairwise.map _ (fun _ _ hn e => hn (Sum.inl.inj e)) hx,
    List.Pairwise.map _ (fun _ _ hn e => hn (Sum.inr.inj e)) hy,?_⟩
  intro x hx' y hy' e
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx'
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy'
  cases e

theorem bipartite_sparse_core {V : Type} {G : Graph V} {R : Region V} {B : List V}
    {D : Nat} (sp : CoreStarSparse G R B D) (hBN : B.Nodup) (hn : 0 < B.length)
    (A : List (CoreComponent G R B)) (hAN : A.Nodup) :
    2*(B.map (coreBigDegree A)).sum < D*(B.length+A.length) := by
  let J := coreBipartite G R B
  let xs : List (CoreTerminal B ⊕ CoreComponent G R B) := B.attach.map Sum.inl ++ A.map Sum.inr
  have hnd := sum_list_nodup (coreTerminals_nodup hBN) hAN
  have hh : xs.length = B.length + A.length := by
    simp [xs]
  have hpos : 0 < xs.length := by omega
  have hd := sp _ J ((zeroStarQuotient (coreIncidence G R B)).subgraph coreBipartite_subgraph)
    xs hnd hpos
  rwa [hh,bipartite_core_degree] at hd

/-- The independent star contraction bound for the concrete small-center torso. -/
theorem core_torso_sparse {V : Type} {G : Graph V} {R : Region V} {B : List V}
    {D T : Nat} (sp : CoreStarSparse G R B D) (hBN : B.Nodup) (hn : 0 < B.length)
    (C : List (CoreComponent G R B)) (hT : 2 ≤ T) (hD : 0 < D) :
    (B.map (fun v => (coreNear (smallCoreCenters C T) v).length)).sum < (D*T)*B.length := by
  classical
  let small := smallCoreCenters C T
  let J := coreIncidence G R B
  let K := coreTorso G small
  let options (c : CoreComponent G R B) : List (CoreTerminal B) :=
    if c ∈ small then incidentTerminals c else []
  let leaves := selectVertices (fun c => 0 < (options c).length) small
  have hnum := using_neighbor_lists (J := J) (K := K) (vertices := B.attach)
    (coreTerminals_nodup hBN) leaves options
    (fun c hc => (mem_selectVertices.mp hc).2) T D hT (by
      intro c x hx
      by_cases hc : c ∈ small
      · exact incidentTerminals_mem.mp (by simpa [options,hc] using hx)
      · simp [options,hc] at hx)
    (by
      intro c
      by_cases hc : c ∈ small
      · have h := (mem_selectVertices.mp hc).2
        simpa [options,hc,incidentTerminals_length] using h
      · simp [options,hc])
    (by
      intro x y hxy
      rcases hxy.2 with hdir | ⟨c,hc,hx,hy⟩
      · exact Or.inl hdir
      · have hx' : x ∈ options c := by simpa [options,hc] using incidentTerminals_mem.mpr hx
        have hy' : y ∈ options c := by simpa [options,hc] using incidentTerminals_mem.mpr hy
        have hc' : c ∈ leaves := mem_selectVertices.mpr ⟨hc,List.length_pos_of_mem hx'⟩
        exact Or.inr ⟨c,hc',hx',hy'⟩)
    (fun assign ha => Nat.le_of_lt (sp _ _ (assignmentStarQuotient J assign ha)
      B.attach (coreTerminals_nodup hBN) (by simpa using hn)))
  have hnum' : 2*arcCount K B.attach ≤ (D*T)*B.length := by
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hnum
  have hpos : 0 < (D*T)*B.length := Nat.mul_pos (Nat.mul_pos hD (by omega)) hn
  change (B.map (fun v => (coreNear small v).length)).sum < _
  rw [← torso_core_degree small]
  change arcCount K B.attach < _
  omega


def coreGood {V : Type} {G : Graph V} {R : Region V} {B : List V}
    (A small : List (CoreComponent G R B)) (D T : Nat) (x : V) : Prop :=
    coreBigDegree A x ≤ 4*D ∧ (coreNear small x).length ≤ 4*D*T

/-- The auxiliary graph on large centers completes the large neighbors
of each good terminal into a clique. The graph can have extra vertices;
its degree estimate is used on induced subsets of the large centers. -/
def largeAux {V : Type} {G : Graph V} {R : Region V} {B : List V}
    (A small : List (CoreComponent G R B)) (D T : Nat) : Graph (CoreComponent G R B) where
  adj c c' := c ≠ c' ∧ ∃ x ∈ B, coreGood A small D T x ∧
    x ∈ actualNeighborhood c ∧ x ∈ actualNeighborhood c'
  symm := by
    rintro a b ⟨hne,x,hx,hgood,ha,hb⟩
    exact ⟨hne.symm,x,hx,hgood,hb,ha⟩
  loopless := fun _ h => h.1 rfl

def inducedEdges {A : Type} (J : Graph A) (xs : List A) : Graph A where
  adj u v := u ∈ xs ∧ v ∈ xs ∧ J.adj u v
  symm := fun ⟨hu,hv,h⟩ => ⟨hv,hu,J.symm h⟩
  loopless := fun a h => J.loopless a h.2.2

theorem inducedEdges_arcs {A : Type} (J : Graph A) {xs : List A} (hnd : xs.Nodup) :
    arcCount (inducedEdges J xs) xs = arcCount J xs := by
  apply Nat.le_antisymm
  · apply (graphArcs_nodup (G := inducedEdges J xs) hnd).length_le_of_subset
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,_,_,he⟩ := mem_graphArcs.mp h
    exact mem_graphArcs.mpr ⟨ha,hb,he⟩
  · apply (graphArcs_nodup (G := J) hnd).length_le_of_subset
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,he⟩ := mem_graphArcs.mp h
    exact mem_graphArcs.mpr ⟨ha,hb,ha,hb,he⟩

/-- Averaging contractions in the opposite orientation (terminals into
large centers) gives the maximum auxiliary average degree. -/
theorem core_aux_sparse {V : Type} {G : Graph V} {R : Region V} {B : List V}
    {D T : Nat} (sp : CoreStarSparse G R B D) (hD : 2 ≤ D)
    (A small : List (CoreComponent G R B))
    (xs : List (CoreComponent G R B)) (hxs : xs.Nodup) (hsub : xs ⊆ A) (hn : xs ≠ []) :
    arcCount (largeAux A small D T) xs < xs.length*(2*(D*D)+1) := by
  classical
  let C := CoreComponent G R B
  let X := CoreTerminal B
  let J : Graph (C ⊕ X) := bipartite (fun c x => x.val ∈ actualNeighborhood c)
  let K := inducedEdges (largeAux A small D T) xs
  let options (x : X) : List C :=
    if coreGood A small D T x.val then
      selectVertices (fun c => x.val ∈ actualNeighborhood c) xs else []
  let leaves := selectVertices (fun x => 0 < (options x).length) B.attach
  let flip : C ⊕ X → X ⊕ C
    | .inl c => .inr c
    | .inr x => .inl x
  have flipInj : ∀ {u v : C ⊕ X}, flip u = flip v → u = v := by
    intro u v h
    rcases u with (u|u) <;> rcases v with (v|v) <;> simp [flip] at h ⊢ <;> exact h
  have flipAdj : ∀ {u v}, J.adj u v → (coreIncidence G R B).adj (flip u) (flip v) := by
    intro u v h
    rcases u with (u|u) <;> rcases v with (v|v)
    · exact False.elim h
    · exact h
    · exact h
    · exact False.elim h
  have hnum := using_neighbor_lists (J := J) (K := K) xs hxs leaves options
    (fun x hx => (mem_selectVertices.mp hx).2) (4*D) D (by omega) (by
      intro x c hc
      by_cases h : coreGood A small D T x.val
      · have hh : c ∈ selectVertices (fun c => x.val ∈ actualNeighborhood c) xs := by
          simpa [options,h] using hc
        exact (mem_selectVertices.mp hh).2
      · simp [options,h] at hc)
    (by
      intro x
      by_cases h : coreGood A small D T x.val
      · have hN : (selectVertices (fun c => x.val ∈ actualNeighborhood c) xs).Nodup :=
          (selectVertices_sublist _ _).nodup hxs
        have hle : (selectVertices (fun c => x.val ∈ actualNeighborhood c) xs).length
            ≤ coreBigDegree A x.val :=
          hN.length_le_of_subset (fun {_} hc => by
            obtain ⟨hm,he⟩ := mem_selectVertices.mp hc
            exact mem_selectVertices.mpr ⟨hsub hm,he⟩)
        simpa only [options,ite_eq_left h] using Nat.le_trans hle h.1
      · simp [options,h])
    (by
      intro a b hab
      obtain ⟨ha,hb,_,x,hx,hgood,hxa,hxb⟩ := hab
      let x' : X := ⟨x,hx⟩
      have ha' : a ∈ options x' := by
        simp only [options,x',ite_eq_left hgood]
        exact mem_selectVertices.mpr ⟨ha,hxa⟩
      have hb' : b ∈ options x' := by
        simp only [options,x',ite_eq_left hgood]
        exact mem_selectVertices.mpr ⟨hb,hxb⟩
      exact Or.inr ⟨x',mem_selectVertices.mpr ⟨List.mem_attach _ _,List.length_pos_of_mem ha'⟩,ha',hb'⟩)
    (fun assign ha => Nat.le_of_lt (sp _ _ ((assignmentStarQuotient J assign ha).embedSource
      flip flipInj flipAdj) xs hxs (List.length_pos_iff.mpr hn)))
  have hh : 2*arcCount K xs ≤ 2*(xs.length*(2*(D*D))) := by
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at hnum ⊢
    omega
  have hm := Nat.le_of_mul_le_mul_left hh (by decide : 0 < 2)
  rw [← inducedEdges_arcs _ hxs,Nat.mul_succ]
  change arcCount K xs < _
  have hp := List.length_pos_iff.mpr hn
  omega

/-- The entire incidence-to-sparse-case bridge for §4.2. The actual
components, auxiliary graph, Markov data, and controlled footprints are
constructed, given only sparsity of all one-star contractions. -/
noncomputable def actual_sparse_data {V P : Type} {H : Graph P} {G : Graph V} {R : Region V}
    {b t D T : Nat} {B : List V} (hb : 0 < b) (hD : 2 ≤ D)
    (hT : T = 8*D*(16*b*(D*D))) (hBN : B.Nodup) (hn : 0 < B.length)
    (hBR : ∀ x ∈ B, R x) (hB : ValidCore H G R (2*t) B)
    (enum : List V) (hall : ∀ x, R x → x ∈ enum)
    (sp : CoreStarSparse G R B D) :
    SparseExchangeData (A := CoreComponent G R B) G R B b (D*D) t D T := by
  let ex := exists_components_enum G R B enum hall
  let C := Classical.choose ex
  have hC := Classical.choose_spec ex
  let large := largeCoreCenters C T
  let small := smallCoreCenters C T
  have hl : large.Nodup := (selectVertices_sublist _ _).nodup hC.1
  have hin := bipartite_sparse_core sp hBN hn large hl
  have hlow := lower_large_incidence C T
  have ht' : 2 ≤ T := by
    rw [hT]
    have hp : 0 < 16*b*(D*D) := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
    have h := Nat.mul_le_mul_left (8*D) (show 1 ≤ 16*b*(D*D) by omega)
    omega
  have hq : 0 < 16*b*(D*D) := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  have hinc := few_large_centers (L := 16*b*(D*D)) (D := D)
    (by omega) hq (by rwa [← hT]) hin
  refine {
    centers := large
    centers_nodup := hl
    K := largeAux large small D T
    sees := fun x c => x ∈ actualNeighborhood c
    bigDegree := coreBigDegree large
    near := coreNear small
    around := actualNeighborhood
    near_core := fun x _ => coreNear_subset small x
    around_core := fun a _ => ⟨(selectVertices_sublist _ _).subset,actualNeighborhood_size hB hBN a⟩
    footprint_cover := actual_footprint_cover C hC.2 T hBR
    sparse_large := hinc.2
    sparse_incidence := hinc.1
    sparse_small := core_torso_sparse sp hBN hn C ht' (by omega)
    induced_degree := ?_
    clique := ?_
  }
  · intro xs hxs hsub hne
    rw [← arcCount_rows]
    exact core_aux_sparse sp hD large small xs hxs hsub hne
  · intro x hx hbig hsmall a ha a' ha' hs hs' hne
    exact ⟨hne,x,hx,⟨hbig,hsmall⟩,hs,hs'⟩

end ErdosPosa
