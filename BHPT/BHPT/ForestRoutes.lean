module
public import BHPT.Rooting

@[expose] public section

namespace BHPT.AtomPrep

/-- Root routes in a forest. No embedding probabilities are involved
in the small-piece pruning. Routes record the endpoints. -/
structure ForestRoutes (α : Type) where
  route : α→List α
  endpoint : ∀ x,(route x).getLast?=some x
  distinct : ∀ x,(route x).Nodup
  ancestor : ∀ x y,x∈route y→route x <+: route y

namespace ForestRoutes

variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem self_mem (R : ForestRoutes α) (x : α) : x∈R.route x :=
  List.mem_of_getLast? (R.endpoint x)

omit [DecidableEq α] in
theorem same_prefix_endpoint {A B : List α} {x : α}
    (h : A <+: B) (H : B.Nodup) (ax : A.getLast?=some x) (bx : B.getLast?=some x) :
    A=B := by
  obtain ⟨S,e⟩ := h
  cases S with
  | nil => simpa only [List.append_nil] using e
  | cons z S =>
    have bs : (z::S).getLast?=some x := by
      rw [←e,List.getLast?_append] at bx
      cases k : (z::S).getLast? with
      | none => have impossible := List.getLast?_eq_none_iff.mp k
                contradiction
      | some w => rw [k] at bx; exact bx
    have both : (A++z::S).Nodup := e ▸ H
    exact False.elim ((List.nodup_append.mp both).2.2 x (List.mem_of_getLast? ax)
      x (List.mem_of_getLast? bs) rfl)

omit [DecidableEq α] in
theorem common_prefix_endpoint {A B W : List α} {x : α}
    (a : A <+: W) (b : B <+: W) (N : W.Nodup)
    (ax : A.getLast?=some x) (bx : B.getLast?=some x) : A=B := by
  rcases List.prefix_or_prefix_of_prefix a b with h|h
  · exact same_prefix_endpoint h (b.sublist.nodup N) ax bx
  · exact (same_prefix_endpoint h (a.sublist.nodup N) bx ax).symm

omit [DecidableEq α] in
theorem first_child (R : ForestRoutes α) {p x : α}
    (mem : p∈R.route x) (ne : x≠p) :
    ∃ u,R.route u=R.route p++[u] ∧ u∈R.route x := by
  obtain ⟨S, e⟩ := R.ancestor _ _ mem
  cases S with
  | nil =>
    have e := congrArg List.getLast? e
    rw [List.append_nil,R.endpoint,R.endpoint] at e
    exact False.elim (ne (Option.some.inj e).symm)
  | cons u S =>
    have hu : u∈R.route x := by rw [←e]; simp
    have pr : R.route p++[u] <+: R.route x := ⟨S,by simpa only [List.append_assoc,List.singleton_append] using e⟩
    exact ⟨u,common_prefix_endpoint (R.ancestor _ _ hu) pr (R.distinct x) (R.endpoint u) (by simp),hu⟩

omit [DecidableEq α] in
theorem unique_child (R : ForestRoutes α) {p u w x : α}
    (hu : R.route u=R.route p++[u]) (hw : R.route w=R.route p++[w])
    (ux : u∈R.route x) (wx : w∈R.route x) : u=w := by
  have a := R.ancestor u x ux
  have b := R.ancestor w x wx
  have e : R.route u=R.route w := by
    rcases List.prefix_or_prefix_of_prefix a b with h|h
    · exact h.eq_of_length (by rw [hu,hw]; simp)
    · exact (h.eq_of_length (by rw [hu,hw]; simp)).symm
  exact Option.some.inj ((R.endpoint u).symm.trans ((congrArg List.getLast? e).trans (R.endpoint w)))

def Desc (R : ForestRoutes α) (U : List α) (x : α) : List α :=
  U.filter (fun z => decide (x∈R.route z))

theorem mem_desc (R : ForestRoutes α) {U : List α} {x y : α} :
    y∈R.Desc U x ↔ y∈U ∧ x∈R.route y := by simp [Desc]

def Closed (R : ForestRoutes α) (U : List α) : Prop :=
  ∀ y∈U,∀ z∈R.route y,z∈U

def Link (R : ForestRoutes α) (x y : α) : Prop :=
  R.route y=R.route x++[y] ∨ R.route x=R.route y++[x]

omit [DecidableEq α] in
theorem link_symm (R : ForestRoutes α) {x y : α} (h : R.Link x y) : R.Link y x :=
  h.symm

omit [DecidableEq α] in
theorem link_desc (R : ForestRoutes α) {x y p : α} (h : R.Link x y)
    (hx : x≠p) (hy : y≠p) :
    p∈R.route x ↔ p∈R.route y := by
  rcases h with e|e
  · rw [e]; simp [hy.symm]
  · rw [e]; simp [hx.symm]

omit [DecidableEq α] in
theorem cut_child_ne (R : ForestRoutes α) {p u : α}
    (h : R.route u=R.route p++[u]) : u≠p := by
  intro e
  subst u
  have h' := congrArg List.length h
  simp at h'

omit [DecidableEq α] in
theorem parent_of_child (R : ForestRoutes α) {p u x : α}
    (e : R.route u=R.route p++[u]) (m : u∈R.route x) : p∈R.route x :=
  (R.ancestor _ _ m).mem (by rw [e]; exact List.mem_append_left _ (R.self_mem p))

omit [DecidableEq α] in
theorem cut_not_in_child (R : ForestRoutes α) {p u : α}
    (e : R.route u=R.route p++[u]) : ¬u∈R.route p := by
  have d := R.distinct u
  rw [e,List.nodup_append] at d
  exact fun h => d.2.2 u h u (by simp) rfl

theorem outer_closed (R : ForestRoutes α) {U : List α} (cl : R.Closed U) (p : α) :
    R.Closed (U.filter fun x => decide (p∉R.route x)) := by
  intro y hy z hz
  have a : y∈U ∧ p∉R.route y := by simpa only [List.mem_filter,decide_eq_true_eq] using hy
  apply List.mem_filter.mpr
  exact ⟨cl y a.1 z hz,decide_eq_true (fun h => a.2 ((R.ancestor z y hz).mem h))⟩

omit [DecidableEq α] in
theorem filter_split_count (U : List α) (P : α→Bool) :
    (U.filter P).length+(U.filter fun x => !(P x)).length=U.length := by
  induction U with
  | nil => rfl
  | cons x U ih =>
    cases h : P x <;> simp only [List.filter_cons,h,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_false,ite_true,List.length_cons,Nat.add_assoc] <;> omega

omit [DecidableEq α] in
theorem max_on_nonempty (L : List α) (f : α→Nat) (ne : L≠[]) :
    ∃ c∈L,∀ x∈L,f x≤f c := by
  induction L with
  | nil => exact False.elim (ne rfl)
  | cons a A ih =>
    by_cases empty : A=[]
    · subst A; exact ⟨a,by simp,by simp⟩
    · obtain ⟨c,hc,m⟩ := ih empty
      by_cases h : f a≤f c
      · exact ⟨c,List.mem_cons_of_mem a hc,fun x hx => by
          rcases List.mem_cons.mp hx with rfl|hx
          · exact h
          · exact m _ hx⟩
      · exact ⟨a,by simp,fun x hx => by
          rcases List.mem_cons.mp hx with rfl|hx
          · exact Nat.le_refl _
          · exact Nat.le_trans (m _ hx) (by omega)⟩

/-- A real disjoint partition of the unmarked vertices into bounded
lists; any surviving edge belongs to a single list. -/
structure Pruning (R : ForestRoutes α) (U : List α) (K : Nat) where
  marks : List α
  blocks : List (List α)
  marks_nodup : marks.Nodup
  marks_in : marks ⊆ U
  charge : (K+1)*marks.length≤U.length
  mark_large : ∀ x∈marks,K<(R.Desc U x).length
  small : ∀ B∈blocks,B.length≤K
  live : ∀ B∈blocks,∀ x∈B,x∈U ∧ x∉marks
  cover : ∀ x∈U,x∉marks→∃ B∈blocks,x∈B
  disjoint : ∀ A∈blocks,∀ B∈blocks,∀ x∈A,x∈B→A=B
  edge : ∀ x∈U,∀ y∈U,x∉marks→y∉marks→R.Link x y→∃ B∈blocks,x∈B ∧ y∈B

def childBlocks (R : ForestRoutes α) (U : List α) (p : α) : List (List α) :=
  (U.filter (fun u => decide (R.route u=R.route p++[u]))).map (R.Desc U)

theorem mem_child_block (R : ForestRoutes α) {U : List α} {p : α} {B : List α} :
    B∈R.childBlocks U p ↔ ∃ u∈U,R.route u=R.route p++[u] ∧ R.Desc U u=B := by
  simp only [childBlocks,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨u,⟨h,e⟩,rfl⟩
    exact ⟨u,h,e,rfl⟩
  · rintro ⟨u,h,e,rfl⟩
    exact ⟨u,⟨h,e⟩,rfl⟩

theorem child_blocks_disjoint (R : ForestRoutes α) {U : List α} {p : α}
    {A B : List α} (ha : A∈R.childBlocks U p) (hb : B∈R.childBlocks U p)
    {x : α} (xa : x∈A) (xb : x∈B) : A=B := by
  obtain ⟨u,_,eu,rfl⟩ := R.mem_child_block.mp ha
  obtain ⟨w,_,ew,rfl⟩ := R.mem_child_block.mp hb
  rw [R.unique_child eu ew (R.mem_desc.mp xa).2 (R.mem_desc.mp xb).2]

theorem child_cover (R : ForestRoutes α) {U : List α} (cl : R.Closed U)
    {p x : α} (hx : x∈U) (mem : p∈R.route x) (ne : x≠p) :
    ∃ B∈R.childBlocks U p,x∈B := by
  obtain ⟨u,e,h⟩ := R.first_child mem ne
  exact ⟨R.Desc U u,R.mem_child_block.mpr ⟨u,cl x hx u h,e,rfl⟩,R.mem_desc.mpr ⟨hx,h⟩⟩

theorem child_edge (R : ForestRoutes α) {U : List α} (cl : R.Closed U)
    {p x y : α} (hx : x∈U) (hy : y∈U) (mem : p∈R.route x)
    (nx : x≠p) (ny : y≠p) (link : R.Link x y) :
    ∃ B∈R.childBlocks U p,x∈B ∧ y∈B := by
  rcases link with e|e
  · obtain ⟨u,eu,h⟩ := R.first_child mem nx
    exact ⟨R.Desc U u,R.mem_child_block.mpr ⟨u,cl x hx u h,eu,rfl⟩,R.mem_desc.mpr ⟨hx,h⟩,
      R.mem_desc.mpr ⟨hy,by rw [e]; exact List.mem_append_left _ h⟩⟩
  · have mem' := (R.link_desc (.inr e) nx ny).mp mem
    obtain ⟨u,eu,h⟩ := R.first_child mem' ny
    exact ⟨R.Desc U u,R.mem_child_block.mpr ⟨u,cl y hy u h,eu,rfl⟩,
      R.mem_desc.mpr ⟨hx,by rw [e]; exact List.mem_append_left _ h⟩,R.mem_desc.mpr ⟨hy,h⟩⟩

end ForestRoutes
end BHPT.AtomPrep
