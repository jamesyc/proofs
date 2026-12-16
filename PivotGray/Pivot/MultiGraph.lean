module
public import Pivot.Promotion
public import Pivot.Chain.Replacement
public import Pivot.Local.Optional

/-! # Parallel copies of undirected edges

An edge between two vertices has a natural-number label strictly
below its multiplicity. The number of choices for an edge is finite
but unbounded. Starting from the underlying simple parent maps, one
coordinate at a time is expanded into the clique of its copies.
-/

@[expose] public section
namespace Pivot

structure MultiGraph (n : Nat) where
  base : Graph n
  count : Fin n → Fin n → Nat
  symm : ∀ x y, count x y = count y x
  adj : ∀ x y, base.adj x y ↔ 0 < count x y

namespace MultiGraph
variable {n : Nat} (M : MultiGraph n)

abbrev Word (n : Nat) := Fin n → Fin n × Nat

def parent (x : Word n) (i : Fin n) := (x i).1

/-- Roots have one dummy copy and no outgoing edge. -/
def capacity (x : Word n) (i : Fin n) :=
  if parent x i = i then 1 else M.count i (parent x i)

def Forest (R : Fin n → Prop) (x : Word n) : Prop :=
  M.base.Forest R (parent x) ∧ ∀ i, (x i).2 < M.capacity x i

def Codes (R : Fin n → Prop) := ∃ x y, Hamilton (M.Forest R) Flip x y

def Partial (R : Fin n → Prop) (k : Nat) (x : Word n) : Prop :=
  M.Forest R x ∧ ∀ i : Fin n, k ≤ i.val → (x i).2 = 0

def stamp (x : Word n) (i : Fin n) (a : Nat) (j : Fin n) :=
  if j = i then ((x j).1,a) else x j

@[simp] theorem stamp_self (x : Word n) (i : Fin n) (a : Nat) :
    stamp x i a i = ((x i).1,a) := by simp [stamp]

theorem stamp_else (x : Word n) {i j : Fin n} (a : Nat) (h : j ≠ i) :
    stamp x i a j = x j := by simp [stamp,h]

@[simp] theorem parent_stamp (x : Word n) (i : Fin n) (a : Nat) :
    parent (stamp x i a) = parent x := by
  funext j; simp [parent,stamp]; split <;> rfl

@[simp] theorem cap_stamp (x : Word n) (i : Fin n) (a : Nat) (j : Fin n) :
    M.capacity (stamp x i a) j = M.capacity x j := by simp [capacity]

@[simp] theorem stamp_stamp (x : Word n) (i : Fin n) (a b : Nat) :
    stamp (stamp x i a) i b = stamp x i b := by
  funext j; by_cases e : j = i <;> simp [stamp,e]

@[simp] theorem stamp_same (x : Word n) (i : Fin n) : stamp x i (x i).2 = x := by
  funext j; by_cases e : j = i <;> simp [stamp,e]

theorem positive {R : Fin n → Prop} {x : Word n} (h : M.base.Forest R (parent x))
    (i : Fin n) : 0 < M.capacity x i := by
  unfold capacity
  split
  · decide
  · rename_i ne
    exact (M.adj _ _).mp (h.edge i (fun r => ne (h.fixed i r)))

variable {R : Fin n → Prop}

theorem stamp_valid {x : Word n} (h : M.Forest R x) (i : Fin n) (a : Nat)
    (ha : a < M.capacity x i) : M.Forest R (stamp x i a) := by
  constructor
  · rw [parent_stamp]; exact h.1
  · intro j
    rw [cap_stamp]
    by_cases e : j = i
    · subst j; simpa
    · rw [stamp_else _ _ e]; exact h.2 j

theorem stamp_partial {x : Word n} {i : Fin n} (h : M.Partial R i.val x)
    {a : Nat} (ha : a < M.capacity x i) :
    M.Partial R (i.val+1) (stamp x i a) := by
  refine ⟨M.stamp_valid h.1 _ _ ha,?_⟩
  intro j hj
  rw [stamp_else _ _ (by intro e; subst j; omega)]
  exact h.2 j (by omega)

theorem earlier {x : Word n} {i : Fin n} (h : M.Partial R (i.val+1) x) :
    M.Partial R i.val (stamp x i 0) := by
  refine ⟨M.stamp_valid h.1 _ _ (M.positive h.1.1 _),?_⟩
  intro j hj
  by_cases e : j = i
  · subst j; simp
  · rw [stamp_else _ _ e]; exact h.2 j (by omega)

def Fiber (R : Fin n → Prop) (i : Fin n) (u x : Word n) :=
  M.Partial R (i.val + 1) x ∧ stamp x i 0 = u

theorem fiber_iff {u : Word n} {i : Fin n} (hu : M.Partial R i.val u) (x : Word n) :
    M.Fiber R i u x ↔ ∃ a, a ∈ List.range (M.capacity u i) ∧ stamp u i a = x := by
  constructor
  · rintro ⟨hx,rfl⟩
    exact ⟨(x i).2,by simpa using hx.1.2 i,by simp⟩
  · rintro ⟨a,ha,rfl⟩
    refine ⟨M.stamp_partial hu (List.mem_range.mp ha),?_⟩
    rw [stamp_stamp,← hu.2 i (Nat.le_refl _),stamp_same]

theorem copies (R : Fin n → Prop) (i : Fin n) :
    Fibre.Expansion (M.Partial R i.val) Flip (M.Fiber R i) Flip := by
  constructor
  · intro _ _ _ _ _ a b; exact a.2.symm.trans b.2
  · intro u hu x hx
    obtain ⟨a,ha,rfl⟩ := (M.fiber_iff hu x).mp hx
    obtain ⟨b,hb,p⟩ := cliqueFrom _ ha
    refine ⟨_,(M.fiber_iff hu _).mpr ⟨b,hb,rfl⟩,p.map (stamp u i) ?_ ?_ (M.fiber_iff hu)⟩
    · intro _ _ _ _ eq; simpa using congrArg Prod.snd (congrFun eq i)
    · intro a _ b _ ne
      exact ⟨i,by simp [ne],fun j hj => by simp [stamp,hj]⟩
  · rintro u hu v hv ⟨j,ne,eq⟩ x hx
    obtain ⟨a,ha,rfl⟩ := (M.fiber_iff hu x).mp hx
    by_cases ji : j = i
    · subst j
      refine ⟨stamp v i 0,(M.fiber_iff hv _).mpr ⟨0,List.mem_range.mpr (M.positive hv.1.1 i),rfl⟩,
        i,?_,fun j hj => by simp [stamp,hj,eq j hj]⟩
      intro e
      apply ne
      exact Prod.ext (by simpa using congrArg Prod.fst e)
        ((hu.2 _ (Nat.le_refl _)).trans (hv.2 _ (Nat.le_refl _)).symm)
    · have ui := eq i (Ne.symm ji)
      have cap : M.capacity u i = M.capacity v i := by simp [capacity,parent,ui]; rfl
      refine ⟨stamp v i a,(M.fiber_iff hv _).mpr ⟨a,by rwa [← cap],rfl⟩,
        j,by simpa [stamp,ji] using ne,?_⟩
      intro k hk
      simp [stamp,eq k hk]

theorem zero {f g : Fin n → Fin n} (path : Hamilton (M.base.Forest R) Flip f g) :
    ∃ u v, Hamilton (M.Partial R 0) Flip u v := by
  let init := fun (p : Fin n → Fin n) (i : Fin n) => (p i,0)
  refine ⟨init f,init g,path.map init ?_ ?_ ?_⟩
  · intro x _ y _ eq; exact congrArg parent eq
  · rintro x _ y _ ⟨i,ne,eq⟩
    exact ⟨i,by simp [init,ne],fun j hj => by simp [init,eq j hj]⟩
  · intro x
    constructor
    · intro hx
      refine ⟨_,hx.1.1,?_⟩
      funext i
      exact Prod.ext rfl (hx.2 i (Nat.zero_le _)).symm
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨hp,M.positive (x := init p) hp⟩,fun _ _ => rfl⟩

/-- Replace each possible parent by all copies of its edge. -/
theorem lift (h : M.base.Codes R) : M.Codes R := by
  have aux : ∀ k, k ≤ n → ∃ u v, Hamilton (M.Partial R k) Flip u v := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨_,_,p⟩ := h
      exact M.zero p
    | succ k ih =>
      intro hk
      obtain ⟨u,v,p⟩ := ih (by omega)
      let i : Fin n := ⟨k,by omega⟩
      have first : M.Fiber R i u u := (M.fiber_iff (i := i) p.ends.1 u).mpr
        ⟨0,List.mem_range.mpr (M.positive p.ends.1.1.1 i),
          by rw [← p.ends.1.2 i (Nat.le_refl _),stamp_same]⟩
      obtain ⟨w,_,q⟩ := (M.copies R i).lift p first
      refine ⟨_,_,q.congr ?_⟩
      intro x
      exact ⟨by rintro ⟨_,_,a,_⟩; exact a, fun hx => ⟨_,M.earlier (i := i) hx,hx,rfl⟩⟩
  obtain ⟨u,v,p⟩ := aux n (Nat.le_refl _)
  exact ⟨_,_,p.congr (fun x => ⟨And.left,fun hx => ⟨hx,by intro i hi; omega⟩⟩)⟩

/-- The fixed-root statement with literal parallel labels. -/
theorem rooted (line : ∀ m, m < n → H m) (r : Fin n)
    (conn : Graph.Connected M.base.adj) : M.Codes (· = r) :=
  M.lift (Graph.rootedCodes line r conn)


/-- An undirected tree has a tree as its simple support, with exactly
one permissible copy selected at each support edge. -/
structure SpanningTree (E : Fin n → Fin n → Nat → Prop) : Prop where
  tree : M.base.SpanningTree (fun i j => ∃ a, E i j a)
  symm : ∀ {i j a}, E i j a → E j i a
  legal : ∀ {i j a}, E i j a → a < M.count i j
  unique : ∀ {i j a b}, E i j a → E i j b → a = b

def Edges (x : Word n) (i j : Fin n) (a : Nat) :=
  i ≠ j ∧ (x i = (j,a) ∨ x j = (i,a))

/-- Copy labels are literal: two different copies of the same
endpoint pair may be exchanged. -/
def Exchange (E F : Fin n → Fin n → Nat → Prop) : Prop :=
  ∃ i : Fin n, ∃ p q : Fin n × Nat, p ≠ q ∧
    (∀ u v a, E u v a ∧ ¬ F u v a ↔ Graph.EdgeEq i p.1 u v ∧ a = p.2) ∧
    (∀ u v a, F u v a ∧ ¬ E u v a ↔ Graph.EdgeEq i q.1 u v ∧ a = q.2)

theorem symm_edges {x : Word n} {i j : Fin n} {a : Nat} (h : Edges x i j a) :
    Edges x j i a := ⟨Ne.symm h.1,h.2.symm⟩

theorem support (x : Word n) :
    (fun i j => ∃ a, Edges x i j a) = Graph.Edges (parent x) := by
  funext i j
  apply propext
  constructor
  · rintro ⟨a,e,f | f⟩
    · exact ⟨e,.inl (congrArg Prod.fst f)⟩
    · exact ⟨e,.inr (congrArg Prod.fst f)⟩
  · rintro ⟨e,f | f⟩
    · exact ⟨_,e,.inl (Prod.ext f rfl)⟩
    · exact ⟨_,e,.inr (Prod.ext f rfl)⟩

theorem fixedWord {x : Word n} (hx : M.Forest R x) {i : Fin n} (hi : R i) :
    x i = (i,0) := by
  have e := hx.1.fixed i hi
  have bound := hx.2 i
  rw [capacity,ite_eq_left e] at bound
  exact Prod.ext e (by simp; omega)

theorem no_reverse {x : Word n} (hx : M.Forest R x) {i j : Fin n}
    (e : i ≠ j) (h : parent x i = j) : parent x j ≠ i := by
  subst j
  exact hx.1.noBack (fun hr => e (hx.1.fixed _ hr).symm)

theorem representation {x : Word n} {r : Fin n} (hx : M.Forest (· = r) x) :
    M.SpanningTree (Edges x) := by
  refine ⟨by rw [support]; exact Graph.minimalForest hx.1,symm_edges,?_,?_⟩
  · intro i j a h
    rcases h with ⟨ne,f | f⟩
    · have eq : parent x i = j := congrArg Prod.fst f
      have bound := hx.2 i
      rw [capacity,ite_eq_right (by rw [eq]; exact Ne.symm ne),eq,f] at bound
      exact bound
    · have eq : parent x j = i := congrArg Prod.fst f
      have bound := hx.2 j
      rw [capacity,ite_eq_right (by rw [eq]; exact ne),eq,f] at bound
      rw [M.symm i j]; exact bound
  · rintro i j a b ⟨ne,f | f⟩ ⟨_,g | g⟩
    · exact congrArg Prod.snd (f.symm.trans g)
    · exact False.elim (M.no_reverse hx ne (congrArg Prod.fst f) (congrArg Prod.fst g))
    · exact False.elim (M.no_reverse hx ne (congrArg Prod.fst g) (congrArg Prod.fst f))
    · exact congrArg Prod.snd (f.symm.trans g)

theorem represents (r : Fin n) {E : Fin n → Fin n → Nat → Prop} (h : M.SpanningTree E) :
    ∃ x, M.Forest (· = r) x ∧ Edges x = E := by
  obtain ⟨f,hf,s⟩ := Graph.represents r h.tree
  have choice : ∀ i, ∃ a, (i = r ∧ a = 0) ∨ (i ≠ r ∧ E i (f i) a) := by
    intro i
    by_cases e : i = r
    · exact ⟨0,.inl ⟨e,rfl⟩⟩
    · have he := hf.edges e
      rw [s] at he
      obtain ⟨a,ha⟩ := he
      exact ⟨a,.inr ⟨e,ha⟩⟩
  let c (i : Fin n) := Classical.choose (choice i)
  let x : Word n := fun i => (f i,c i)
  have own : ∀ i, i ≠ r → E i (f i) (c i) :=
    fun i ne => ((Classical.choose_spec (choice i)).resolve_left (fun h => ne h.1)).2
  have hx : M.Forest (· = r) x := by
    refine ⟨hf,?_⟩
    intro i
    change c i < if f i = i then 1 else M.count i (f i)
    rcases Classical.choose_spec (choice i) with ⟨hr,hc⟩ | ⟨hr,he⟩
    · rw [ite_eq_left (hf.fixed i hr),show c i = 0 from hc]
      decide
    · rw [ite_eq_right (hf.nonfixed hr)]
      exact h.legal he
  refine ⟨x,hx,?_⟩
  funext i j a
  apply propext
  constructor
  · rintro ⟨ne,e | e⟩
    · have h1 : f i = j := congrArg Prod.fst e
      have h2 : c i = a := congrArg Prod.snd e
      subst j; subst a
      exact own _ (fun he => ne (hf.fixed _ he).symm)
    · have h1 : f j = i := congrArg Prod.fst e
      have h2 : c j = a := congrArg Prod.snd e
      subst i; subst a
      exact h.symm (own _ (fun he => ne (hf.fixed _ he)))
  · intro e
    have support : Graph.Edges f i j := by rw [s]; exact ⟨a,e⟩
    refine ⟨support.1,?_⟩
    rcases support.2 with h1 | h1
    · subst j
      exact .inl (Prod.ext rfl (h.unique (own i (fun he => support.1 (hf.fixed _ he).symm)) e))
    · subst i
      exact .inr (Prod.ext rfl (h.unique (own j (fun he => support.1 (hf.fixed _ he))) (h.symm e)))

theorem rigid {x y : Word n} (hx : M.Forest R x) (hy : M.Forest R y)
    (eq : Edges x = Edges y) : x = y := by
  have eq' : Graph.Edges (parent x) = Graph.Edges (parent y) := by rw [← support,eq,support]
  have p := hx.1.rigid hy.1 (fun _ _ a => by rw [← eq']; exact a)
  funext i
  by_cases root : R i
  · exact (M.fixedWord hx root).trans (M.fixedWord hy root).symm
  · have ne := hx.1.nonfixed root
    have a : Edges y i (parent x i) (x i).2 := by
      rw [← eq]; exact ⟨Ne.symm ne,.inl rfl⟩
    rcases a.2 with e | e
    · exact e.symm
    · have e' : parent y (parent x i) = i := congrArg Prod.fst e
      rw [← p] at e'
      exact False.elim (hx.1.noBack root e')

theorem lost {x y : Word n} (hx : M.Forest R x) (hy : M.Forest R y) {i : Fin n}
    (ne : x i ≠ y i) (eq : ∀ j, j ≠ i → x j = y j) (u v : Fin n) (a : Nat) :
    Edges x u v a ∧ ¬ Edges y u v a ↔ Graph.EdgeEq i (x i).1 u v ∧ a = (x i).2 := by
  constructor
  · rintro ⟨⟨e,f | f⟩,ny⟩
    · by_cases ui : u = i
      · subst u; rw [f]; exact ⟨.inl ⟨rfl,rfl⟩,rfl⟩
      · exact (ny ⟨e,.inl ((eq u ui).symm.trans f)⟩).elim
    · by_cases vi : v = i
      · subst v; rw [f]; exact ⟨.inr ⟨rfl,rfl⟩,rfl⟩
      · exact (ny ⟨e,.inr ((eq v vi).symm.trans f)⟩).elim
  · have hn : ¬ R i := fun hr => ne ((M.fixedWord hx hr).trans (M.fixedWord hy hr).symm)
    have h : Edges x i (x i).1 (x i).2 := ⟨Ne.symm (hx.1.nonfixed hn),.inl rfl⟩
    have noty : ¬ Edges y i (x i).1 (x i).2 := by
      intro hy'
      rcases hy'.2 with f | f
      · exact ne f.symm
      · exact hx.1.noBack hn (congrArg Prod.fst ((eq _ (hx.1.nonfixed hn)).trans f))
    rintro ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,rfl⟩
    · exact ⟨h,noty⟩
    · exact ⟨symm_edges h,fun e => noty (symm_edges e)⟩

theorem exchange {x y : Word n} (hx : M.Forest R x) (hy : M.Forest R y)
    (h : Flip x y) : Exchange (Edges x) (Edges y) := by
  obtain ⟨i,ne,eq⟩ := h
  exact ⟨i,_,_,ne,M.lost hx hy ne eq,M.lost hy hx (Ne.symm ne) (fun _ h => (eq _ h).symm)⟩

theorem fromCodes {r : Fin n} (codes : M.Codes (· = r)) :
    ∃ T U, Hamilton M.SpanningTree Exchange T U := by
  obtain ⟨x,y,h⟩ := codes
  refine ⟨Edges x,Edges y,h.map Edges ?_ ?_ ?_⟩
  · exact fun _ hx _ hy => M.rigid hx hy
  · exact fun _ hx _ hy => M.exchange hx hy
  · intro E
    constructor
    · exact M.represents r
    · rintro ⟨_,hx,rfl⟩
      exact M.representation hx

end MultiGraph
end Pivot
