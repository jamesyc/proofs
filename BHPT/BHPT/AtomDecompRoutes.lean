module
public import BHPT.GraphPruning

@[expose] public section

namespace BHPT.AtomPrep.ForestRoutes

variable {α : Type} (R : ForestRoutes α) {x y z u v w : α}

/-- Endpoint-inclusive ancestry, and its strict version. -/
def Under (x y : α) := x ∈ R.route y
def Above (x y : α) := R.Under x y ∧ x ≠ y
def Child (x y : α) := R.route y = R.route x ++ [y]

theorem refl (x : α) : R.Under x x := R.self_mem x

theorem trans (h : R.Under x y) (g : R.Under y z) : R.Under x z :=
  (R.ancestor y z g).mem h

theorem le_depth (h : R.Under x y) : (R.route x).length ≤ (R.route y).length :=
  (R.ancestor x y h).sublist.length_le

theorem eq_depth (h : R.Under x y) (e : (R.route x).length=(R.route y).length) : x=y :=
  Option.some.inj ((R.endpoint x).symm.trans ((congrArg List.getLast?
    ((R.ancestor x y h).eq_of_length e)).trans (R.endpoint y)))

theorem lt_depth (h : R.Above x y) : (R.route x).length < (R.route y).length :=
  Nat.lt_of_le_of_ne (R.le_depth h.1) (fun e => h.2 (R.eq_depth h.1 e))

theorem antisymm (a : R.Under x y) (b : R.Under y x) : x=y :=
  R.eq_depth a (Nat.le_antisymm (R.le_depth a) (R.le_depth b))

theorem linear (a : R.Under x z) (b : R.Under y z) : R.Under x y ∨ R.Under y x := by
  rcases List.prefix_or_prefix_of_prefix (R.ancestor _ _ a) (R.ancestor _ _ b) with h|h
  · exact .inl (h.mem (R.self_mem x))
  · exact .inr (h.mem (R.self_mem y))

theorem above_trans (a : R.Above x y) (b : R.Under y z) : R.Above x z :=
  ⟨R.trans a.1 b,fun e => a.2 (R.antisymm a.1 (e.symm ▸ b))⟩

theorem trans_above (a : R.Under x y) (b : R.Above y z) : R.Above x z :=
  ⟨R.trans a b.1,fun e => b.2 (R.antisymm b.1 (e ▸ a))⟩

theorem child_above (h : R.Child x y) : R.Above x y :=
  ⟨R.parent_of_child h (R.self_mem y),(R.cut_child_ne h).symm⟩

theorem parent_unique (a : R.Child x z) (b : R.Child y z) : x=y := by
  apply R.eq_depth
  · rcases R.linear (R.child_above a).1 (R.child_above b).1 with h|h
    · exact h
    · have e : (R.route x).length = (R.route y).length := by
        have q := congrArg List.length a
        have r := congrArg List.length b
        simp only [List.length_append,List.length_singleton] at q r
        omega
      rw [R.eq_depth h e.symm]; exact R.refl _
  · have q := congrArg List.length a
    have r := congrArg List.length b
    simp only [List.length_append,List.length_singleton] at q r
    omega

theorem child_step (c : R.Child y z) (h : R.Above x z) : R.Under x y := by
  have m := h.1
  unfold Under at m
  rw [c] at m
  exact (List.mem_append.mp m).elim id (fun e => False.elim (h.2 (List.mem_singleton.mp e)))

theorem first_step (c : R.Child x u) (h : R.Above x y)
    (uy : R.Under u z) (yz : R.Under y z) : R.Under u y := by
  obtain ⟨v,e,m⟩ := R.first_child h.1 h.2.symm
  have eq := R.unique_child c e uy (R.trans m yz)
  exact eq.symm ▸ m

theorem along (c : R.Child x y) (a : R.Under x z) (b : R.Under z y) :
    z=x ∨ z=y := by
  by_cases e : z=y
  · exact Or.inr e
  · exact .inl (R.antisymm (R.child_step c ⟨b,e⟩) a)

/-- Suppress intervening vertices not in the specified list. -/
def Next (A : List α) (x y : α) : Prop :=
  x∈A ∧ y∈A ∧ R.Above x y ∧ ∀ z∈A,R.Above x z→R.Above z y→False

def Below (A : List α) (x : α) := ∃ y∈A,R.Under x y

def Fork (A : List α) (x : α) := ∃ u v, R.Child x u ∧ R.Child x v ∧ u ≠ v ∧
  R.Below A u ∧ R.Below A v

def HullClosed (A : List α) := ∀ x, R.Fork A x → x∈A

theorem next_left {A : List α} (a : R.Next A x z) (b : R.Next A y z) : x=y := by
  by_cases eq : x=y
  · exact eq
  rcases R.linear a.2.2.1.1 b.2.2.1.1 with h|h
  · exact False.elim (a.2.2.2 _ b.1 ⟨h,eq⟩ b.2.2.1)
  · exact False.elim (b.2.2.2 _ a.1 ⟨h,Ne.symm eq⟩ a.2.2.1)

theorem next_child {A : List α} (a : x∈A) (b : y∈A) (c : R.Child x y) : R.Next A x y :=
  ⟨a,b,R.child_above c,fun _ _ u v =>
    (R.along c u.1 v.1).elim (fun e => u.2 e.symm) v.2⟩

/-- Find a first marked descendant below a specified child. -/
theorem next_of_below {A : List α} (a : x∈A) (c : R.Child x u)
    (w : R.Below A u) : ∃ y, R.Next A x y ∧ R.Under u y := by
  classical
  obtain ⟨z,hz,huz⟩ := w
  let L := (R.route z).filter (fun y => decide (y∈A ∧ R.Under u y))
  have nz : z∈L := List.mem_filter.mpr ⟨R.self_mem _,decide_eq_true ⟨hz,huz⟩⟩
  obtain ⟨y,my,b⟩ := max_on_nonempty L (fun p => (R.route z).length - (R.route p).length)
    (fun e => by rw [e] at nz; cases nz)
  obtain ⟨yz,m⟩ := List.mem_filter.mp my
  obtain ⟨ya,uy⟩ := of_decide_eq_true m
  refine ⟨y,⟨a,ya,R.above_trans (R.child_above c) uy,?_⟩,uy⟩
  intro v va xv vy
  have uv := R.first_step c xv uy vy.1
  have q := b v (List.mem_filter.mpr ⟨R.trans vy.1 yz,decide_eq_true ⟨va,uv⟩⟩)
  have h₁ := R.lt_depth vy
  have h₂ := R.le_depth yz
  omega

/-- Merge any two first marked descendants in a fork-free corridor. -/
theorem next_right {A : List α} (closed : R.HullClosed A) (a : R.Next A x y)
    (b : R.Next A x z) (xu : R.Above x u) (uy : R.Under u y) (uz : R.Under u z) : y=z := by
  classical
  let L := (R.route y).filter (fun v => decide (R.Under u v ∧ R.Under v z))
  have nu : u∈L := List.mem_filter.mpr ⟨uy,decide_eq_true ⟨R.refl _,uz⟩⟩
  obtain ⟨p,mp,deep⟩ := max_on_nonempty L (fun v => (R.route v).length)
    (fun e => by rw [e] at nu; cases nu)
  obtain ⟨py,m⟩ := List.mem_filter.mp mp
  obtain ⟨up,pz⟩ := of_decide_eq_true m
  have xp := R.above_trans xu up
  by_cases ey : p=y
  · subst p
    by_cases e : y=z
    · exact e
    exact False.elim (b.2.2.2 _ a.2.1 xp ⟨pz,e⟩)
  by_cases ez : p=z
  · subst p
    by_cases e : z=y
    · exact e.symm
    exact False.elim (a.2.2.2 _ b.2.1 xp ⟨py,e⟩)
  obtain ⟨r,cr,ry⟩ := R.first_child py (Ne.symm ey)
  obtain ⟨s,cs,sz⟩ := R.first_child pz (Ne.symm ez)
  have ne : r≠s := by
    intro e
    subst s
    have le := deep r (List.mem_filter.mpr ⟨ry,decide_eq_true ⟨R.trans up (R.child_above cr).1,sz⟩⟩)
    exact Nat.not_le.mpr (R.lt_depth (R.child_above cr)) le
  exact False.elim (a.2.2.2 p (closed _ ⟨r,s,cr,cs,ne,⟨y,a.2.1,ry⟩,z,b.2.1,sz⟩) xp ⟨py,ey⟩)

end BHPT.AtomPrep.ForestRoutes
